/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DocGen4

/-! # Generate DiagonaLean's API documentation

The normal `:docs` facet schedules a doc-gen process for each transitive import. Analyze the
project once instead. doc-gen4's analyzer retains the declaration locations of *all* imports,
so the renderer can still link to external declarations without generating their pages.
-/

open Lean DocGen4 DocGen4.DB DocGen4.Output

/-- Write the project pages, bibliography, tactics page, and declaration index to a fresh build
directory. The source base URL points to the exact revision being documented. -/
def main (args : List String) : IO Unit := do
  let [dir, sourceBase] := args | throw <| IO.userError "usage: projectDocs BUILD_DIR SOURCE_URL"
  let buildDir : System.FilePath := dir
  preprocessBibFile buildDir (← IO.FS.readFile "../bibliography.bib") Bibtex.process
  let result ← load (.analyzePrefixModules `DiagonaLean)
  let modules := result.moduleNames.filter result.moduleInfo.contains
  IO.println s!"Generating documentation for {modules.size} DiagonaLean modules"
  let dbName := "api-docs.db"
  updateModuleDb builtinDocstringValues result buildDir dbName none
  let dbPath := buildDir / dbName
  let links : LinkingContext := {
    name2ModIdx := result.name2ModIdx, moduleNames := result.moduleNames, sourceUrls := {} }
  let site ← getSimpleBaseContext buildDir (Hierarchy.fromArray (modules.push `references))
  let sourceLink : SourceLinkerFn := fun _ mod =>
    let path := "/".intercalate (mod.components.map (·.toString (escape := false)))
    SourceLinker.mkGithubSourceLinker s!"{sourceBase}/{path}.lean"
  let (_, entries) ← htmlOutputResultsParallel site dbPath links modules (some sourceLink)
  let db ← openForReading dbPath builtinDocstringValues
  let ctx : SiteContext := {
    result, sourceLinker := sourceLink none
    refsMap := .ofList (site.refs.toList.map fun ref => (ref.citekey, ref)) }
  let docs ← db.loadAllTactics
  let (tactics, _) := docs.mapM Process.TacticInfo.docStringToHtml |>.run {} ctx site
  htmlOutputIndex site entries tactics
