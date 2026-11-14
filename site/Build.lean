import NoGoals
import Site

open NoGoalsSite
open NoGoals.Build (SiteBuild)

/-- Everything specific to this site; `NoGoals.Build.run` owns the rest. -/
def spec : SiteBuild :=
  { bridge := Verified.bridge
    chrome := Render.siteChrome
    -- The About page names the company by its registered name as well.
    cjkAllow := [company.ja]
    -- This site lives inside the NoGoals checkout.
    nogoalsDir := ".." }

def main (args : List String) : IO UInt32 := NoGoals.Build.run spec args
