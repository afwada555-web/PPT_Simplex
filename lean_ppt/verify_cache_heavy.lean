import Ppt.QI4QutritCacheHeavy

open Ppt

/-- `#eval` cross-check of facts proved in `YoungAlgebra` and `QI4QutritCacheHeavy1/2`.
    Run: `lake env lean verify_cache_heavy.lean` -/

#eval do
  let mut failures : Array String := #[]
  let mut passes := 0

  -- weightOfRat checks (8 lemmas)
  IO.print "[ 1/20] weightOfRat_rho_e01_antisym02 ... "
  (← IO.getStdout).flush
  if weightOfRat rho_e01_antisym02 == w_e01_antisym02 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "weightOfRat_rho_e01_antisym02"

  IO.print "[ 2/20] weightOfRat_rho_e01_phi_diag ... "
  (← IO.getStdout).flush
  if weightOfRat rho_e01_phi_diag == w_e01_phi_diag then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "weightOfRat_rho_e01_phi_diag"

  IO.print "[ 3/20] weightOfRat_rho_e00_e00 ... "
  (← IO.getStdout).flush
  if weightOfRat rho_e00_e00 == w_e00_e00 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "weightOfRat_rho_e00_e00"

  IO.print "[ 4/20] weightOfRat_rho_e00_antisym01 ... "
  (← IO.getStdout).flush
  if weightOfRat rho_e00_antisym01 == w_e00_antisym01 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "weightOfRat_rho_e00_antisym01"

  IO.print "[ 5/20] weightOfRat_rho_sym01_phi_diag ... "
  (← IO.getStdout).flush
  if weightOfRat rho_sym01_phi_diag == w_sym01_phi_diag then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "weightOfRat_rho_sym01_phi_diag"

  IO.print "[ 6/20] weightOfRat_rho_antisym01_antisym01 ... "
  (← IO.getStdout).flush
  if weightOfRat rho_antisym01_antisym01 == w_antisym01_antisym01 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "weightOfRat_rho_antisym01_antisym01"

  IO.print "[ 7/20] weightOfRat_rho_e00_e01 ... "
  (← IO.getStdout).flush
  if weightOfRat rho_e00_e01 == w_e00_e01 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "weightOfRat_rho_e00_e01"

  IO.print "[ 8/20] weightOfRat_rho_e01_antisym01 ... "
  (← IO.getStdout).flush
  if weightOfRat rho_e01_antisym01 == w_e01_antisym01 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "weightOfRat_rho_e01_antisym01"

  -- Young projector computation (shared)
  IO.println "Computing Young projectors..."
  (← IO.getStdout).flush
  let p4 := youngProjectorRawRat YoungShape4.y4
  IO.println "  p4 computed"
  (← IO.getStdout).flush
  let p31 := youngProjectorRawRat YoungShape4.y31
  IO.println "  p31 computed"
  (← IO.getStdout).flush
  let p22 := youngProjectorRawRat YoungShape4.y22
  IO.println "  p22 computed"
  (← IO.getStdout).flush
  let p211 := youngProjectorRawRat YoungShape4.y211
  IO.println "  p211 computed"
  (← IO.getStdout).flush

  -- Young projector idempotent (4 shapes)
  IO.print "[ 9/20] idempotent_y4 (p4*p4 == p4) ... "
  (← IO.getStdout).flush
  if p4 * p4 == p4 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "idempotent_y4"

  IO.print "[10/20] idempotent_y31 (p31*p31 == p31) ... "
  (← IO.getStdout).flush
  if p31 * p31 == p31 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "idempotent_y31"

  IO.print "[11/20] idempotent_y22 (p22*p22 == p22) ... "
  (← IO.getStdout).flush
  if p22 * p22 == p22 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "idempotent_y22"

  IO.print "[12/20] idempotent_y211 (p211*p211 == p211) ... "
  (← IO.getStdout).flush
  if p211 * p211 == p211 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "idempotent_y211"

  -- Young projector transpose (4 shapes)
  IO.print "[13/20] transpose_y4 ... "
  (← IO.getStdout).flush
  if p4.transpose == p4 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "transpose_y4"

  IO.print "[14/20] transpose_y31 ... "
  (← IO.getStdout).flush
  if p31.transpose == p31 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "transpose_y31"

  IO.print "[15/20] transpose_y22 ... "
  (← IO.getStdout).flush
  if p22.transpose == p22 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "transpose_y22"

  IO.print "[16/20] transpose_y211 ... "
  (← IO.getStdout).flush
  if p211.transpose == p211 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "transpose_y211"

  -- Young projector trace (4 shapes)
  IO.print "[17/20] trace_y4 ... "
  (← IO.getStdout).flush
  if Matrix.trace (youngProjectorRawRat YoungShape4.y4) == youngProjectorTraceRat YoungShape4.y4 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "trace_y4"

  IO.print "[18/20] trace_y31 ... "
  (← IO.getStdout).flush
  if Matrix.trace (youngProjectorRawRat YoungShape4.y31) == youngProjectorTraceRat YoungShape4.y31 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "trace_y31"

  IO.print "[19/20] trace_y22 ... "
  (← IO.getStdout).flush
  if Matrix.trace (youngProjectorRawRat YoungShape4.y22) == youngProjectorTraceRat YoungShape4.y22 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "trace_y22"

  IO.print "[20/20] trace_y211 ... "
  (← IO.getStdout).flush
  if Matrix.trace (youngProjectorRawRat YoungShape4.y211) == youngProjectorTraceRat YoungShape4.y211 then
    IO.println "OK"
    passes := passes + 1
  else
    IO.println "FAIL"
    failures := failures.push "trace_y211"

  -- Report
  IO.println ""
  if failures.isEmpty then
    IO.println s!"All {passes} checks PASSED. No counterexamples found."
  else do
    IO.println s!"FAILURES ({failures.size} / {passes + failures.size}):"
    for f in failures do
      IO.println s!"  COUNTEREXAMPLE: {f}"
