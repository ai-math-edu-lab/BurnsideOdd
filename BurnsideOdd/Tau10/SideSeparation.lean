import BurnsideOdd.SpBroadD

namespace BurnsideOdd.Hat19

open RankCtx RankR S71 S71b S71c L510

variable {α : Type*}

theorem not_sep_of_side {C : RankCtx α} (ax : C.Axioms) {D W : List α} (hD : C.Side D)
    (sep : C.Sep W) (hW : W <:+: D) : False := by
  obtain ⟨w,c,hc,hf,hw,hl⟩ := sep
  have := ax.runs hD hc hf (hw.trans hW)
  omega

end BurnsideOdd.Hat19
