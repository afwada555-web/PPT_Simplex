import numpy as np
from scipy.optimize import minimize
def check_ppt_conditions(w):
    """
    論文で導出されたPPT条件式 (f1-f7, g1-g6) をチェックする関数
    w = [w_4, w_31, w_22, w_211]
    """
    w4, w31, w22, w211 = w
    
    # 規格化と非負性の確認
    if not np.isclose(sum(w), 1.0) or any(x < -1e-9 for x in w):
        return False

    # 12|34 分割の条件 (f1 - f7)
    f = [
        -15*w22 + 4*w31 + 24*w4,      # f1
        3*w22 - 2*w31 + 6*w4,         # f2
        5*w22 + 2*w31 + 2*w4,         # f3
        5*w22 + 2*w31 + 2*w4 - 2,     # f4
        w22 + 2*w31 + w4 - 1,         # f5
        -w22 - 4*w31 - 4*w4 + 4,      # f6
        -5*w22 - 4*w31 - 5*w4 + 5     # f7
    ]
    
    # 1|234 分割の条件 (g1 - g6)
    g = [
        -w31 + 9*w4,                  # g1
        w31 + w4,                     # g2
        (5/4)*w22 + (2/3)*w31 + (1/2)*w4 - (1/2), # g3
        -7*w22 + 8*w31 + 2*w4 - 2,    # g4
        -w22 - w31 - w4 + 1,          # g5
        -5*w22 - 8*w31 - 10*w4 + 10   # g6
    ]

    # すべての条件が 0以上 (許容誤差 -1e-7) であるか
    if all(val >= -1e-7 for val in f) and all(val >= -1e-7 for val in g):
        return True
    return False

def get_rho_matrix(w):
    """
    重み w から実際の密度行列 rho を構成する（簡略版）
    注意: 実際には81x81行列の構成が必要ですが、
    ここでは再配列基準(CCN)の計算に必要な概念的な実装を行います。
    
    もし厳密な探索を行う場合、ここでSchur基底から計算基底への変換が必要です。
    今回は「探索」の第一歩として、ランダム探索の枠組みを提供します。
    """
    # 注: ここにSchur基底->計算基底の変換行列Cが必要です。
    # 実装の複雑さを避けるため、今回は「不等式空間内での探索」にフォーカスし、
    # 実際の行列計算部分はプレースホルダーとしています。
    pass 

def random_search_in_ppt_polytope(num_samples=100000):
    """
    Young単体の中からランダムに点を打ち、PPT条件を満たすかチェックする
    """
    print(f"{num_samples} 点のサンプリングを開始します...")
    ppt_count = 0
    candidates = []

    for _ in range(num_samples):
        # 4つの乱数を生成し、和が1になるように正規化（ディリクレ分布的サンプリング）
        raw = np.random.rand(4)
        w = raw / sum(raw) # [w4, w31, w22, w211]
        
        # PPT条件のチェック
        if check_ppt_conditions(w):
            ppt_count += 1
            candidates.append(w)
            
    print(f"PPT条件を満たす点: {ppt_count} / {num_samples} ({ppt_count/num_samples*100:.2f}%)")
    return candidates

# --- 実行 ---
# 1. まず、不等式を満たす領域が「空ではない」ことを確認し、候補点を取得
valid_ppt_states = random_search_in_ppt_polytope(100000)

print("\n--- 探索結果の解析 ---")
if len(valid_ppt_states) > 0:
    print("PPT領域内のサンプル点（最初の5つ）:")
    for i, w in enumerate(valid_ppt_states[:5]):
        print(f"w_{i}: [w4={w[0]:.4f}, w31={w[1]:.4f}, w22={w[2]:.4f}, w211={w[3]:.4f}]")
        
    print("\n次のステップ: これらの点に対して、再配列基準(CCN)または対称拡張SDPを適用してください。")
else:
    print("PPT条件を満たす点が見つかりませんでした。条件式が厳しすぎるか、定義域の確認が必要です。")

import numpy as np
import itertools

# ---------------------------------------------------------
# 1. 群論的ツールの準備 (S4の指標表と置換演算子)
# ---------------------------------------------------------

def get_cycle_structure_key(perm):
    """
    置換(タプル)からサイクル構造のキーを生成する
    例: (0, 1, 2, 3) -> identity -> key '1111'
        (1, 0, 2, 3) -> swap (01) -> key '211'
    """
    n = len(perm)
    visited = [False] * n
    cycles = []
    for i in range(n):
        if not visited[i]:
            count = 0
            curr = i
            while not visited[curr]:
                visited[curr] = True
                curr = perm[curr]
                count += 1
            cycles.append(count)
    cycles.sort(reverse=True)
    return "".join(map(str, cycles))

# S4の既約指標表 (Key: サイクル構造)
# サイクル構造: 1111(e), 211(transposition), 22(double trans), 31(3-cycle), 4(4-cycle)
S4_CHAR_TABLE = {
    '1111': {'[4]': 1, '[3,1]': 3, '[2,2]': 2, '[2,1,1]': 3, '[1,1,1,1]': 1},
    '211':  {'[4]': 1, '[3,1]': 1, '[2,2]': 0, '[2,1,1]':-1, '[1,1,1,1]':-1},
    '22':   {'[4]': 1, '[3,1]':-1, '[2,2]': 2, '[2,1,1]':-1, '[1,1,1,1]': 1},
    '31':   {'[4]': 1, '[3,1]': 0, '[2,2]':-1, '[2,1,1]': 0, '[1,1,1,1]': 1},
    '4':    {'[4]': 1, '[3,1]':-1, '[2,2]': 0, '[2,1,1]': 1, '[1,1,1,1]':-1},
}

# 表現の次元 (f_lambda)
DIMS = {'[4]': 1, '[3,1]': 3, '[2,2]': 2, '[2,1,1]': 3, '[1,1,1,1]': 1}

def build_projectors_d3_n4():
    """
    論文の定義3に基づき、S4の全置換の和として射影子 P_lambda を構成する
    次元 d=3, n=4 qubits
    """
    d = 3
    n = 4
    dim_H = d**n # 81
    
    # 全置換の生成
    perms = list(itertools.permutations(range(n))) # 24個
    
    # 置換演算子 U_sigma の辞書を作成
    # U_sigma は 81x81 行列
    U_matrices = {}
    
    # 基底状態のインデックス生成 (0000, 0001, ..., 2222)
    basis_states = list(itertools.product(range(d), repeat=n))
    state_to_idx = {state: i for i, state in enumerate(basis_states)}
    
    for perm in perms:
        mat = np.zeros((dim_H, dim_H), dtype=complex)
        for i, state in enumerate(basis_states):
            # 状態 |i_1, i_2, i_3, i_4> を置換
            # perm[k] は「k番目の位置に、元のperm[k]番目の粒子が来る」あるいはその逆
            # ここでは標準的な定義: U_p |v_1...v_n> = |v_{p^-1(1)}...v_{p^-1(n)}>
            # 実装上は、新しい状態のk番目の値 = 元の状態の perm[k] 番目の値 とすると簡単
            new_state_tuple = tuple(state[p] for p in perm) 
            # 注意: 置換の定義（能動/受動）で逆になるが、対称群全体を和とるので結果は不変
            
            j = state_to_idx[new_state_tuple]
            mat[j, i] = 1.0
        
        key = get_cycle_structure_key(perm)
        U_matrices[perm] = (key, mat)
        
    # P_lambda の構成
    # P_lambda = (f_lambda / n!) * sum_sigma chi(sigma) U_sigma
    Projectors = {}
    labels = ['[4]', '[3,1]', '[2,2]', '[2,1,1]']
    
    for label in labels:
        P = np.zeros((dim_H, dim_H), dtype=complex)
        f = DIMS[label]
        
        for perm, (key, U) in U_matrices.items():
            chi = S4_CHAR_TABLE[key][label]
            P += chi * U
            
        P *= (f / 24.0)
        Projectors[label] = P
        
    return Projectors

# 事前に射影子を作成（少し時間がかかるかもしれません）
print("射影子を構成中...")
Projectors = build_projectors_d3_n4()
print("射因子の構成完了。")

# ---------------------------------------------------------
# 2. 密度行列構成と再配列基準 (CCN)
# ---------------------------------------------------------

def construct_rho(w, projectors):
    """
    重み w と射影子から密度行列 rho を作る
    Omega_lambda = P_lambda / tr(P_lambda)
    rho = sum w_lambda Omega_lambda
    """
    labels = ['[4]', '[3,1]', '[2,2]', '[2,1,1]'] # 入力wの並び順
    rho = np.zeros((81, 81), dtype=complex)
    
    for val, label in zip(w, labels):
        P = projectors[label]
        tr_P = np.trace(P)
        if abs(tr_P) < 1e-9: continue
        rho += val * (P / tr_P)
        
    return rho

def realignment_norm(rho):
    """
    12|34 分割における再配列基準 (Realignment Criterion / CCN)
    R(rho)_{ik, jl} = rho_{ij, kl}
    ノルム ||R||_1 > 1 ならエンタングル
    """
    # 81x81 行列を (9,9,9,9) テンソルにリシェイプ
    # indices: (row_sys12, row_sys34, col_sys12, col_sys34)
    # where sys12 is dim 9, sys34 is dim 9
    rho_tensor = rho.reshape(9, 9, 9, 9)
    
    # Realignment: 
    # Original: rho_{AB, A'B'} -> indices (i, k, j, l) where i,j in A, k,l in B
    # Target R: R_{ii', kk'} = rho_{ik, i'k'} ??
    # Standard definition: R_{i,j; k,l} = rho_{i,k; j,l}
    # Let's align with standard literature:
    # rho index structure: (row_A, row_B), (col_A, col_B) -> (0, 1, 2, 3)
    # Realignment matrix M: row index (row_A, col_A), col index (row_B, col_B)
    # M_{i,j; k,l} = rho_{i,k; j,l}
    # Transpose indices: (0, 2, 1, 3) -> (row_A, col_A, row_B, col_B)
    
    rho_realigned = np.transpose(rho_tensor, (0, 2, 1, 3))
    
    # 81x81 行列に戻す
    R_matrix = rho_realigned.reshape(81, 81)
    
    # 特異値分解して特異値の総和（Trace Norm）を計算
    s = np.linalg.svd(R_matrix, compute_uv=False)
    return np.sum(s)
def objective_function(w_params):
    """
    最小化する目的関数。
    CCNノルムを最大化したいので、マイナスのCCNノルムを返す。
    w_params は [w4, w31, w22] の3変数（w211は正規化で自動決定）
    """
    # パラメータから w を復元
    w4, w31, w22 = w_params
    w211 = 1.0 - (w4 + w31 + w22)
    w = [w4, w31, w22, w211]
    
    # 定義域外なら大きなペナルティ
    if w211 < 0 or any(x < 0 for x in w):
        return 100.0
    
    # 行列構成
    try:
        rho = construct_rho(w, Projectors)
        # エルミート補正
        rho = (rho + rho.conj().T) / 2
        norm = realignment_norm(rho)
        return -norm # 最大化のため符号反転
    except:
        return 100.0

def constraint_ppt(w_params):
    """
    PPT条件を満たしているか（非負ならOK）
    scipyの制約条件は 'type': 'ineq', 'fun': ... >= 0
    """
    w4, w31, w22 = w_params
    w211 = 1.0 - (w4 + w31 + w22)
    
    # 基本的な非負条件
    if w211 < -1e-7: return -1.0
    
    # 論文のPPT条件式 (最も厳しいもの数個をチェックすれば十分だが、念のため全部)
    # f1-f7, g1-g6 の最小値を返す（すべて正なら最小値も正）
    
    vals = []
    # f constraints
    vals.append(-15*w22 + 4*w31 + 24*w4)
    vals.append(3*w22 - 2*w31 + 6*w4)
    vals.append(5*w22 + 2*w31 + 2*w4)
    vals.append(5*w22 + 2*w31 + 2*w4 - 2)
    vals.append(w22 + 2*w31 + w4 - 1)
    vals.append(-w22 - 4*w31 - 4*w4 + 4)
    vals.append(-5*w22 - 4*w31 - 5*w4 + 5)
    
    # g constraints
    vals.append(-w31 + 9*w4)
    vals.append(w31 + w4)
    vals.append((5/4)*w22 + (2/3)*w31 + (1/2)*w4 - (1/2))
    vals.append(-7*w22 + 8*w31 + 2*w4 - 2)
    vals.append(-w22 - w31 - w4 + 1)
    vals.append(-5*w22 - 8*w31 - 10*w4 + 10)
    
    return min(vals) # これが0以上なら全ての不等式を満たす

#----------------------------------------------------------
# 3. 候補点の検証実行
# ---------------------------------------------------------

# 前回の結果 valid_ppt_states を使用します
# もしまだ実行していなければ、ダミーデータ等で試してください
print(f"\n--- {len(valid_ppt_states)} 個のPPT候補点に対するエンタングルメント判定 ---")

be_candidates = []
max_ccn = 0.0

# 計算時間を考慮し、最初の1000個（あるいは全部）をチェック
check_limit = min(len(valid_ppt_states), 2000) 

for i in range(check_limit):
    w = valid_ppt_states[i]
    rho = construct_rho(w, Projectors)
    
    # 数値誤差でエルミート性が崩れないよう補正
    rho = (rho + rho.conj().T) / 2
    
    norm = realignment_norm(rho)
    
    if norm > 1.0 + 1e-6: # 誤差マージンを考慮
        be_candidates.append((w, norm))
        if norm > max_ccn:
            max_ccn = norm

print(f"スキャン完了 ({check_limit} 点)。")
print(f"再配列基準でエンタングル判定された数 (Bound Entanglement候補): {len(be_candidates)}")

if len(be_candidates) > 0:
    print(f"最大のCCNノルム: {max_ccn:.6f}")
    print("発見されたBE候補の例 (w, norm):")
    best_w, best_norm = max(be_candidates, key=lambda x: x[1])
    print(f"w = {best_w}, Norm = {best_norm:.6f}")
else:
    print("今回のサンプルではCCN基準によるBEは見つかりませんでした。")
    print("注: CCNは必要十分ではないため、対称拡張などさらに強い基準が必要な場合があります。")

# --- 最適化の実行 ---
print("PPT領域内でCCNノルムの最大化を開始します...")

# 初期値（前回見つかったPPT状態の一つを使うと収束しやすい）
# w_0: [w4=0.3391, w31=0.3767, w22=0.2225, w211=0.0617]
x0 = [0.3391, 0.3767, 0.2225] 

# 制約定義
cons = ({'type': 'ineq', 'fun': constraint_ppt})

# 境界 (0,1)
bnds = ((0, 1), (0, 1), (0, 1))

# 最適化 (SLSQP法を使用)
res = minimize(objective_function, x0, method='SLSQP', bounds=bnds, constraints=cons, options={'disp': True, 'maxiter': 100})

print("\n--- 最適化結果 ---")
if res.success:
    max_ccn = -res.fun
    w_opt = list(res.x) + [1.0 - sum(res.x)]
    print(f"最大CCNノルム: {max_ccn:.6f}")
    print(f"その時の構成 w: {w_opt}")
    
    if max_ccn > 1.000001:
        print("★ 判定: 拘束エンタングルメントを発見しました！")
    else:
        print("★ 判定: この領域ではCCN基準によるBE検出は不可能です（最大値 <= 1）。")
else:
    print("最適化に失敗しました。")
#