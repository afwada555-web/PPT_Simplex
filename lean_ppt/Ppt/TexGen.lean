import Ppt.Basic
import Ppt.LinearIneq
import Ppt.Vertices
import Ppt.Atoms
import Ppt.Bisep

namespace Ppt.TexGen

/-- Convert a rational number to TeX fraction notation. -/
def ratToTex (r : Rat) : String :=
  if r.den = 1 then
    toString r.num
  else if r.num < 0 then
    s!"-\\tfrac\{{-r.num}}\{{r.den}}"
  else
    s!"\\tfrac\{{r.num}}\{{r.den}}"

/-- Convert a Weight to TeX tuple notation. -/
def weightToTex (w : Weight) : String :=
  let w4 := ratToTex w.w4
  let w31 := ratToTex w.w31
  let w22 := ratToTex w.w22
  let w211 := ratToTex w.w211
  s!"\\bigl({w4}, {w31}, {w22}, {w211}\\bigr)"

/-- Vertex data with name, weight, and biseparable certificate description. -/
structure VertexData where
  name : String
  leanName : String
  weight : Weight
  certificate : String

def vertexDataList : List VertexData := [
  { name := "V1", leanName := "wV1", weight := wV1,
    certificate := "\\tfrac{1}{5}\\ket{\\psi_{22}}\\!\\bra{\\psi_{22}} + \\tfrac{7}{10}\\ket{\\psi_{\\mathrm{mix}}}\\!\\bra{\\psi_{\\mathrm{mix}}} + \\tfrac{1}{10}\\ket{\\phi_{12|34}^{\\mathrm{cross}}}\\!\\bra{\\phi_{12|34}^{\\mathrm{cross}}}" },
  { name := "V2", leanName := "wV2", weight := wV2,
    certificate := "\\tfrac{7}{115}\\ket{\\psi_0}\\!\\bra{\\psi_0} + \\tfrac{24}{115}\\ket{\\psi_{22}}\\!\\bra{\\psi_{22}} + \\tfrac{84}{115}\\ket{\\psi_{\\mathrm{mix}}}\\!\\bra{\\psi_{\\mathrm{mix}}}" },
  { name := "V3", leanName := "wV3", weight := wV3,
    certificate := "\\tfrac{1}{14}\\ket{\\psi_0}\\!\\bra{\\psi_0} + \\tfrac{2}{7}\\ket{\\psi_{22}}\\!\\bra{\\psi_{22}} + \\tfrac{9}{14}\\ket{\\phi_{12|34}^{\\mathrm{anti/sym}}}\\!\\bra{\\phi_{12|34}^{\\mathrm{anti/sym}}}" },
  { name := "V4", leanName := "wV4", weight := wV4,
    certificate := "\\tfrac{3}{23}\\ket{\\psi_0}\\!\\bra{\\psi_0} + \\tfrac{8}{23}\\ket{\\psi_{22}}\\!\\bra{\\psi_{22}} + \\tfrac{12}{23}\\ket{\\phi_{12|34}^{\\mathrm{anti/sym}}}\\!\\bra{\\phi_{12|34}^{\\mathrm{anti/sym}}}" },
  { name := "V5", leanName := "wV5", weight := wV5,
    certificate := "\\ket{0001}\\!\\bra{0001}" },
  { name := "V6", leanName := "wV6", weight := wV6,
    certificate := "\\ket{\\psi_0}\\!\\bra{\\psi_0}" }
]

/-- Generate vertices table TeX content. -/
def generateVerticesTable : String :=
  let header := "\\begin{tabular}{@{}c|c|l@{}}\n  \\toprule\n  頂点 & Young 重み $w$ & biseparable certificate \\\\ \\midrule\n"
  let footer := "  \\bottomrule\n\\end{tabular}\n"
  let rows := vertexDataList.map fun v =>
    let weightTex := weightToTex v.weight
    s!"  $\\mathrm\{{v.name}}$ & ${weightTex}$ & ${v.certificate}$ \\\\\n"
  header ++ String.join rows ++ footer

/-- Linear inequality value data. -/
structure IneqValues where
  f1 : Rat
  f2 : Rat
  f3 : Rat
  f4 : Rat
  f5 : Rat
  f6 : Rat
  f7 : Rat
  g1 : Rat
  g2 : Rat
  g3 : Rat
  g4 : Rat
  g5 : Rat
  g6 : Rat

def evalIneqs (w : Weight) : IneqValues :=
  { f1 := f1 w, f2 := f2 w, f3 := f3 w, f4 := f4 w
  , f5 := f5 w, f6 := f6 w, f7 := f7 w
  , g1 := g1 w, g2 := g2 w, g3 := g3 w
  , g4 := g4 w, g5 := g5 w, g6 := g6 w }

/-- Generate inequality values table TeX content. -/
def generateIneqValuesTable : String :=
  let header := "\\begin{tabular}{@{}c|ccccccc|cccccc@{}}\n  \\toprule\n  頂点 & $f_1$ & $f_2$ & $f_3$ & $f_4$ & $f_5$ & $f_6$ & $f_7$ & $g_1$ & $g_2$ & $g_3$ & $g_4$ & $g_5$ & $g_6$ \\\\ \\midrule\n"
  let footer := "  \\bottomrule\n\\end{tabular}\n"
  let rows := vertexDataList.map fun v =>
    let vals := evalIneqs v.weight
    let f1s := ratToTex vals.f1
    let f2s := ratToTex vals.f2
    let f3s := ratToTex vals.f3
    let f4s := ratToTex vals.f4
    let f5s := ratToTex vals.f5
    let f6s := ratToTex vals.f6
    let f7s := ratToTex vals.f7
    let g1s := ratToTex vals.g1
    let g2s := ratToTex vals.g2
    let g3s := ratToTex vals.g3
    let g4s := ratToTex vals.g4
    let g5s := ratToTex vals.g5
    let g6s := ratToTex vals.g6
    s!"  $\\mathrm\{{v.name}}$ & ${f1s}$ & ${f2s}$ & ${f3s}$ & ${f4s}$ & ${f5s}$ & ${f6s}$ & ${f7s}$ & ${g1s}$ & ${g2s}$ & ${g3s}$ & ${g4s}$ & ${g5s}$ & ${g6s}$ \\\\\n"
  header ++ String.join rows ++ footer

/-- Generate linear inequality definitions in align environment. -/
def generateLinearIneqDefinitions : String :=
  let header := "% Auto-generated from Lean: LinearIneq.lean\n\\begin{subequations}\\label{eq:PPT-1234-gen}\n\\begin{align}\n"
  let footer := "\\end{align}\n\\end{subequations}\n"
  let f1 := "f_1(w) &= -15 w_{22} + 4 w_{31} + 24 w_4, \\label{eq:gen-f1}\\\\\n"
  let f2 := "f_2(w) &= 3 w_{22} - 2 w_{31} + 6 w_4, \\label{eq:gen-f2}\\\\\n"
  let f3 := "f_3(w) &= 5 w_{22} + 2 w_{31} + 2 w_4, \\label{eq:gen-f3}\\\\\n"
  let f4 := "f_4(w) &= 5 w_{22} + 2 w_{31} + 2 w_4 - 2, \\label{eq:gen-f4}\\\\\n"
  let f5 := "f_5(w) &= w_{22} + 2 w_{31} + w_4 - 1, \\label{eq:gen-f5}\\\\\n"
  let f6 := "f_6(w) &= -w_{22} - 4 w_{31} - 4 w_4 + 4, \\label{eq:gen-f6}\\\\\n"
  let f7 := "f_7(w) &= -5 w_{22} - 4 w_{31} - 5 w_4 + 5. \\label{eq:gen-f7}"
  header ++ f1 ++ f2 ++ f3 ++ f4 ++ f5 ++ f6 ++ f7 ++ "\n" ++ footer

/-- Generate 1|234 linear inequality definitions. -/
def generateLinearIneqDefinitions1234 : String :=
  let header := "% Auto-generated from Lean: LinearIneq.lean\n\\begin{subequations}\\label{eq:PPT-1-234-gen}\n\\begin{align}\n"
  let footer := "\\end{align}\n\\end{subequations}\n"
  let g1 := "g_1(w) &= -w_{31} + 9 w_4, \\label{eq:gen-g1}\\\\\n"
  let g2 := "g_2(w) &= w_{31} + w_4, \\label{eq:gen-g2}\\\\\n"
  let g3 := "g_3(w) &= \\tfrac{5}{4} w_{22} + \\tfrac{2}{3} w_{31} + \\tfrac{1}{2} w_4 - \\tfrac{1}{2}, \\label{eq:gen-g3}\\\\\n"
  let g4 := "g_4(w) &= -7 w_{22} + 8 w_{31} + 2 w_4 - 2, \\label{eq:gen-g4}\\\\\n"
  let g5 := "g_5(w) &= -w_{22} - w_{31} - w_4 + 1, \\label{eq:gen-g5}\\\\\n"
  let g6 := "g_6(w) &= -5 w_{22} - 8 w_{31} - 10 w_4 + 10. \\label{eq:gen-g6}"
  header ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ "\n" ++ footer

/-- Generate vertex definitions in align environment. -/
def generateVertexDefinitions : String :=
  let header := "% Auto-generated from Lean: Vertices.lean\n\\begin{align}\n"
  let footer := "\\end{align}\n"
  let v1 := "w_{\\mathrm{V1}} &= \\Bigl(\\tfrac{1}{20},\\,\\tfrac{9}{20},\\,\\tfrac{1}{5},\\,\\tfrac{3}{10}\\Bigr), & \\text{(Lean: \\leandef{wV1})} \\label{eq:gen-vertex-V1}\\\\\n"
  let v2 := "w_{\\mathrm{V2}} &= \\Bigl(\\tfrac{7}{115},\\,\\tfrac{48}{115},\\,\\tfrac{24}{115},\\,\\tfrac{36}{115}\\Bigr), & \\text{(Lean: \\leandef{wV2})} \\label{eq:gen-vertex-V2}\\\\\n"
  let v3 := "w_{\\mathrm{V3}} &= \\Bigl(\\tfrac{1}{14},\\,\\tfrac{9}{14},\\,\\tfrac{2}{7},\\,0\\Bigr), & \\text{(Lean: \\leandef{wV3})} \\label{eq:gen-vertex-V3}\\\\\n"
  let v4 := "w_{\\mathrm{V4}} &= \\Bigl(\\tfrac{3}{23},\\,\\tfrac{12}{23},\\,\\tfrac{8}{23},\\,0\\Bigr), & \\text{(Lean: \\leandef{wV4})} \\label{eq:gen-vertex-V4}\\\\\n"
  let v5 := "w_{\\mathrm{V5}} &= \\Bigl(\\tfrac{1}{4},\\,\\tfrac{3}{4},\\,0,\\,0\\Bigr), & \\text{(Lean: \\leandef{wV5})} \\label{eq:gen-vertex-V5}\\\\\n"
  let v6 := "w_{\\mathrm{V6}} &= (1,\\,0,\\,0,\\,0). & \\text{(Lean: \\leandef{wV6})} \\label{eq:gen-vertex-V6}"
  header ++ v1 ++ v2 ++ v3 ++ v4 ++ v5 ++ v6 ++ "\n" ++ footer

/-- Atom data structure for TeX generation. -/
structure AtomData where
  name : String
  texName : String
  leanName : String
  weight : String  -- TeX representation

def atomDataList : List AtomData := [
  { name := "psi0", texName := "\\psi_0", leanName := "Atom.psi0",
    weight := "(1,0,0,0)" },
  { name := "psi22", texName := "\\psi_{22}", leanName := "Atom.psi22",
    weight := "(0,0,1,0)" },
  { name := "psimix", texName := "\\psi_{\\mathrm{mix}}", leanName := "Atom.psimix",
    weight := "\\bigl(0,\\tfrac{4}{7},0,\\tfrac{3}{7}\\bigr)" },
  { name := "product12Cross34", texName := "\\phi^{\\mathrm{cross}}", leanName := "Atom.product12Cross34",
    weight := "\\bigl(\\tfrac{1}{2},\\tfrac{1}{2},0,0\\bigr)" },
  { name := "antisym12Sym34", texName := "\\phi^{\\mathrm{anti/sym}}", leanName := "Atom.antisym12Sym34",
    weight := "(0,1,0,0)" },
  { name := "basis0001", texName := "0001", leanName := "Atom.basis0001",
    weight := "\\bigl(\\tfrac{1}{4},\\tfrac{3}{4},0,0\\bigr)" }
]

/-- Generate biseparable atom definitions. -/
def generateAtomDefinitions : String :=
  let header := "% Auto-generated from Lean: Atoms.lean\n\\begin{align}\n"
  let footer := "\\end{align}\n"
  let rows := atomDataList.map fun a =>
    "&\\ket{" ++ a.texName ++ "}, & \\Phi(\\ket{" ++ a.texName ++ "}\\!\\bra{" ++ a.texName ++ "}) &= " ++ a.weight ++ ", & \\text{(Lean: \\leandef{" ++ a.leanName ++ "})} \\\\\n"
  header ++ String.join rows ++ footer

/-- Bisep decomposition data. -/
structure BisepDecompData where
  vertex : String
  decomp : String  -- TeX representation

def bisepDecompDataList : List BisepDecompData := [
  { vertex := "V1",
    decomp := "\\tfrac{9}{10}\\bigl(\\tfrac{2}{9}\\cdot\\Phi(\\psi_{22}) + \\tfrac{7}{9}\\cdot\\Phi(\\psi_{\\mathrm{mix}})\\bigr) + \\tfrac{1}{10}\\cdot\\Phi(\\phi^{\\mathrm{cross}})" },
  { vertex := "V2",
    decomp := "\\tfrac{31}{115}\\bigl(\\tfrac{7}{31}\\cdot\\Phi(\\psi_0) + \\tfrac{24}{31}\\cdot\\Phi(\\psi_{22})\\bigr) + \\tfrac{84}{115}\\cdot\\Phi(\\psi_{\\mathrm{mix}})" },
  { vertex := "V3",
    decomp := "\\tfrac{5}{14}\\bigl(\\tfrac{1}{5}\\cdot\\Phi(\\psi_0) + \\tfrac{4}{5}\\cdot\\Phi(\\psi_{22})\\bigr) + \\tfrac{9}{14}\\cdot\\Phi(\\phi^{\\mathrm{anti/sym}})" },
  { vertex := "V4",
    decomp := "\\tfrac{11}{23}\\bigl(\\tfrac{3}{11}\\cdot\\Phi(\\psi_0) + \\tfrac{8}{11}\\cdot\\Phi(\\psi_{22})\\bigr) + \\tfrac{12}{23}\\cdot\\Phi(\\phi^{\\mathrm{anti/sym}})" },
  { vertex := "V5",
    decomp := "\\Phi(0001)" },
  { vertex := "V6",
    decomp := "\\Phi(\\psi_0)" }
]

/-- Generate biseparable decompositions in align environment. -/
def generateBisepDecompositions : String :=
  let header := "% Auto-generated from Lean: Bisep.lean\n\\begin{align}\n"
  let footer := "\\end{align}\n"
  let rows := bisepDecompDataList.map fun d =>
    "w_{\\mathrm{" ++ d.vertex ++ "}} &= " ++ d.decomp ++ ", \\label{eq:gen-bisep-" ++ d.vertex ++ "}\\\\\n"
  -- Remove trailing \\ from last row
  let rowsStr := String.join rows
  let cleaned := rowsStr.dropRightWhile (· ≠ ',')
  header ++ cleaned ++ ".\n" ++ footer

end Ppt.TexGen
