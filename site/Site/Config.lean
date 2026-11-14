import NoGoals.DSL

namespace NoGoalsSite

open NoGoals (AssetPath)
open NoGoals.DSL

/-- The product's name, written once: every sentence on the site that names
    it interpolates this. -/
def product : String := "NoGoals"

/-- The operating company's legal name. The English pages give the Japanese
    one too, as the registered name. -/
def company : L := ⟨"片山総合開発合同会社", "Katayama Integrated Development LLC"⟩

/-- The public repository, as a path under github.com. The Get started page
    clones it and the About page links to it. -/
def repoPath := "/katayama-integrated-dev/nogoals"

/-- English is the unprefixed language (the audience is wherever Lean and
    static sites are); Japanese lives under `/ja/`. -/
def config : SiteConfig := {
  name := L.same product
  copyrightHolder := some company
  canonicalBaseUrl := "https://nogoals.org"
  defaultLang := .en
  logoPath := AssetPath.lit "assets/images/logo.png"
  langNames := ⟨"日本語", "English"⟩
}

end NoGoalsSite
