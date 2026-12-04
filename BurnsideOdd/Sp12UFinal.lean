import BurnsideOdd.Sp12UFinish

namespace BurnsideOdd.Sp12U

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D

theorem burnside_infinite_449_of_remaining {m n : ℕ} (hm : 2≤m) (odd : n%2=1) (hn : 449≤n)
    (two : RankTwoProduct m n 12) (thick : ThickProduct m n 12)
    (p₀ : TightPrepNone m n 12) (p₁ : TightPrepOne m n 12) (p₂ : TightPrepBoth m n 12) :
    Infinite (Burnside m n) :=
  Sp12D.burnside_infinite_449_of_named hm odd hn two thick (unprepCap odd hn)
    (unprepClipTrim odd hn) (unprepTwoFlank odd hn) p₀ p₁ p₂

end BurnsideOdd.Sp12U
