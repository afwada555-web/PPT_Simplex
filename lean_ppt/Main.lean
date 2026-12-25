import Ppt.TexGen

open Ppt.TexGen

def main : IO Unit := do
  let outputDir := "../sections/generated"

  -- Ensure output directory exists
  IO.FS.createDirAll outputDir

  -- Generate vertices table
  let verticesTable := generateVerticesTable
  IO.FS.writeFile (outputDir ++ "/ppt_vertices_table.tex") verticesTable
  IO.println s!"Generated: {outputDir}/ppt_vertices_table.tex"

  -- Generate inequality values table
  let ineqTable := generateIneqValuesTable
  IO.FS.writeFile (outputDir ++ "/ppt_inequality_values.tex") ineqTable
  IO.println s!"Generated: {outputDir}/ppt_inequality_values.tex"

  -- Generate linear inequality definitions (12|34 partition)
  let ineqDefs := generateLinearIneqDefinitions
  IO.FS.writeFile (outputDir ++ "/ppt_inequality_definitions_1234.tex") ineqDefs
  IO.println s!"Generated: {outputDir}/ppt_inequality_definitions_1234.tex"

  -- Generate linear inequality definitions (1|234 partition)
  let ineqDefs1234 := generateLinearIneqDefinitions1234
  IO.FS.writeFile (outputDir ++ "/ppt_inequality_definitions_1_234.tex") ineqDefs1234
  IO.println s!"Generated: {outputDir}/ppt_inequality_definitions_1_234.tex"

  -- Generate vertex definitions
  let vertexDefs := generateVertexDefinitions
  IO.FS.writeFile (outputDir ++ "/ppt_vertex_definitions.tex") vertexDefs
  IO.println s!"Generated: {outputDir}/ppt_vertex_definitions.tex"

  -- Generate atom definitions
  let atomDefs := generateAtomDefinitions
  IO.FS.writeFile (outputDir ++ "/bisep_atom_definitions.tex") atomDefs
  IO.println s!"Generated: {outputDir}/bisep_atom_definitions.tex"

  -- Generate biseparable decompositions
  let bisepDecomps := generateBisepDecompositions
  IO.FS.writeFile (outputDir ++ "/bisep_decompositions.tex") bisepDecomps
  IO.println s!"Generated: {outputDir}/bisep_decompositions.tex"

  IO.println "TeX generation complete."
