import BurnsideOdd.Sp12XStream
import BurnsideOdd.FactorShape
import BurnsideOdd.NoFarB

namespace BurnsideOdd.Sp12Y

open RankCtx RankR Ind S71 S71b S71c GapMid Sp12X

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem central_clear {W G L I R S : Wd m} {x y : Fin m × Bool} {b : ℕ} {v : Wd m}
    (word : W=G++(L++[x]++I++[y]++R)++S)
    (short : S47.Short (ctxR T) 63 (L++[x]++I++[y]++R))
    (near : ∀ c∈(ctxR T).Root, ¬FracPower c (L++[x]))
    (far : ∀ c∈(ctxR T).Root, ¬FracPower c ([y]++R))
    (high : OccAt (ctxR T) 63 W b v) (early : b < G.length+L.length+I.length+2) :
    b+v.length ≤ G.length+L.length := by
  by_contra! reach
  obtain ⟨c,hc,fc,big⟩ := high.root
  let Q := L++[x]++I++[y]++R
  have size : Q.length=L.length+I.length+2+R.length := by simp only [Q,List.length_append,List.length_singleton];omega
  have total : G.length+Q.length ≤ W.length := by rw [word];change G.length+Q.length ≤ (G++Q++S).length;simp
  by_cases left : b ≤ G.length
  · have eq : W=G++(L++[x])++(I++[y]++R++S) := by simpa only [List.append_assoc] using word
    have sub := win_sub W (i:=b) (l:=v.length) (j:=G.length) (m:=(L++[x]).length)
      left (by simp only [List.length_append,List.length_singleton];omega) high.end_le
    rw [high.win,win_of_eq eq] at sub
    exact near c hc (S47.frac_sub fc sub)
  by_cases right : G.length+Q.length ≤ b+v.length
  · let P := G++L++[x]++I
    have pl : P.length=G.length+L.length+I.length+1 := by simp only [P,List.length_append,List.length_singleton];omega
    have eq : W=P++([y]++R)++S := by simpa only [P,List.append_assoc] using word
    have sub := win_sub W (i:=b) (l:=v.length) (j:=P.length) (m:=([y]++R).length)
      (by omega) (by simp only [List.length_append,List.length_singleton];omega) high.end_le
    rw [high.win,win_of_eq eq] at sub
    exact far c hc (S47.frac_sub fc sub)
  have sub := win_sub W (i:=G.length) (l:=Q.length) (j:=b) (m:=v.length) (by omega) (by omega) total
  change W=G++Q++S at word
  rw [high.win,win_of_eq word] at sub
  exact (Nat.not_lt_of_ge big) (short c hc v sub fc)

theorem long_pair_guard {G L I R J J' d P u S : Wd m} {x y : Fin m × Bool}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    (hd : d∈(ctxR T).Root) (powers : [x]++I++[y]=GapMid.pw d 12 ++ GapMid.pw d 12)
    (short : S47.Short (ctxR T) 63 (L++[x]++I++[y]++R))
    (near : ∀ c∈(ctxR T).Root, ¬FracPower c (L++[x]))
    (far : ∀ c∈(ctxR T).Root, ¬FracPower c ([y]++R))
    (scan : G++(L++[x]++I++[y]++R)++J ∈ S47.SCan (ctxR T) ((n:ℚ)-137))
    (can : G++(L++[x]++I++[y]++R)++J' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) (G++(L++[x]++I++[y]++R)++J) P u S)
    (before : P.length ≤ G.length+L.length) : False := by
  let F := GapMid.pw d 12
  let X := (G++L)++F++F
  have pos := ((hyps T (by omega) (by decide) (by omega)).1.root_primitive d hd).length_pos
  have sz := congrArg List.length powers
  simp only [List.length_append,List.length_singleton,length_pw] at sz
  have xl : X.length=G.length+L.length+I.length+2 := by simp only [X,F,List.length_append,length_pw];omega
  have w (K : Wd m) : X++(R++K)=G++(L++[x]++I++[y]++R)++K := by
    change (G++L++GapMid.pw d 12++GapMid.pw d 12)++(R++K)=_
    simp only [List.append_assoc] at powers ⊢
    rw [← List.append_assoc (GapMid.pw d 12) (GapMid.pw d 12),← powers]
    simp only [List.append_assoc]
  have sep : (ctxR T).Sep F :=
    ⟨F,d,hd,⟨12,List.infix_refl _⟩,List.infix_refl _,by rw [length_pw];exact le_rfl⟩
  apply two_separator_guard T spec odd hn (X:=X) (U:=G++L) (F:=F) (R:=R++J) (R':=R++J') rfl sep hd
    (by rwa [w]) (by rwa [w]) (by rw [w];exact turn) (by omega)
  all_goals
    intro b v oc early
    rw [List.length_append]
    exact central_clear T (w _) short near far oc (by omega)

end BurnsideOdd.Sp12Y
