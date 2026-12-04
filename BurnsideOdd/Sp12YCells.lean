import BurnsideOdd.Sp12XStream

namespace BurnsideOdd.Sp12Y

open RankCtx RankR S71 S71b S71c GapMid Sp12X

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem opposite_no_entry {X G F Y R u : Wd m} {b : ℕ}
    (eq : X=G++F++Y++R) (short : S47.Short (ctxR T) 26 (F++Y))
    (pass : Passes (ctxR T) Y) (start : G.length ≤ b)
    (stop : b ≤ G.length+F.length) (oc : OccAt (ctxR T) 63 X b u) : False := by
  obtain ⟨c,hc,fc,big⟩ := oc.root
  have ends := oc.end_le
  have eq' : X=G++(F++Y)++R := by simpa only [List.append_assoc] using eq
  have len : G.length+(F++Y).length ≤ X.length := by rw [eq'];simp
  by_cases far : G.length+F.length+Y.length ≤ b+u.length
  · have sub := win_sub X (i:=b) (l:=u.length) (j:=(G++F).length) (m:=Y.length)
      (by simpa using stop) (by simpa using far) ends
    rw [oc.win,win_of_eq eq] at sub
    exact pass.2 c hc (S47.frac_sub fc sub)
  · have sub := win_sub X (i:=G.length) (l:=(F++Y).length) (j:=b) (m:=u.length)
      start (by simp only [List.length_append];omega) len
    rw [oc.win,win_of_eq eq'] at sub
    have := short c hc u sub fc
    omega

theorem clipped_three {Z A G Y R R' P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449 ≤ n)
    (z : Z=G++Y++Y++Y++R) (a : A=G++Y++Y++Y++R') (pass : Passes (ctxR T) Y)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-137))
    (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ (G++Y).length)
    (inward : ∀ W ∈ [Z,A], ∀ b v, G.length ≤ b → b < (G++Y++Y++Y).length →
      OccAt (ctxR T) 63 W b v → False) : False := by
  apply passing_pair_guard T spec odd hn (G:=G++Y) z a pass scan can turn before
  intro W hw b v oc early
  have cut : b < (G++Y++Y++Y).length := by simp only [List.length_append] at early ⊢;omega
  by_cases inside : G.length ≤ b
  · exact (inward W hw b v inside cut oc).elim
  obtain ⟨J,word⟩ : ∃ J, W=G++Y++Y++Y++J := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_,z⟩
    · exact ⟨_,a⟩
  by_contra! beyond
  have sub := win_sub W (i:=b) (l:=v.length) (j:=G.length) (m:=Y.length)
    (by omega) (by rw [List.length_append] at beyond;omega) oc.end_le
  have eq : W=G++Y++(Y++Y++J) := by simpa only [List.append_assoc] using word
  rw [oc.win,win_of_eq eq] at sub
  obtain ⟨c,hc,fc,_⟩ := oc.root
  exact pass.2 c hc (S47.frac_sub fc sub)

theorem anchored_two {P u S D E Y R R' : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449 ≤ n)
    (pass : Passes (ctxR T) Y) (side : S47.Short (ctxR T) 12 D)
    (short : S47.Short (ctxR T) 26 (E++Y++Y))
    (scan : (P++u++D++E++Y++Y)++R ∈ S47.SCan (ctxR T) ((n:ℚ)-137))
    (can : (P++u++D++E++Y++Y)++R' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) ((P++u++D++E++Y++Y)++R) P u S)
    (inward : ∀ J ∈ [R,R'], ∀ b v, (P++u++D).length ≤ b → b < (P++u++D++E++Y++Y).length →
      OccAt (ctxR T) 63 ((P++u++D++E++Y++Y)++J) b v → False) : False := by
  let G := P++u++D++E
  let B := G++Y++Y
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have yp : 0 < Y.length := by
    obtain ⟨c,hc,h⟩ := pass.1
    have := (ax.root_primitive c hc).length_pos
    have le := h.length_le
    rw [length_pw] at le
    omega
  have gs : G.length=P.length+u.length+D.length+E.length := by simp [G,Nat.add_assoc]
  have bs : B.length=G.length+2*Y.length := by simp only [B,List.length_append];omega
  have hcommon : (ctxR T).LongOcc 63 (B++R) P u S := turn.1
  obtain ⟨S',guard'⟩ := L519.longOcc_common_prefix (R':=R') hcommon (by omega)
  apply passing_pair_guard T spec odd hn (Z:=B++R) (A:=B++R') (G:=G) rfl rfl pass scan can turn (by omega)
  intro W hw b v oc early
  obtain ⟨J,hJ,eq,guard⟩ : ∃ J ∈ [R,R'], W=B++J ∧ OccAt (ctxR T) 63 W P.length u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨R,by simp,rfl,P,S,hcommon,rfl⟩
    · exact ⟨R',by simp,rfl,P,S',guard',rfl⟩
  by_cases inside : (P++u++D).length ≤ b
  · exact (inward J hJ b v inside (by change b<B.length;omega) (eq ▸ oc)).elim
  have left : b < G.length := by simp only [List.length_append] at inside;omega
  by_cases pre : b < P.length
  · have := oc.lt_end ax (by change 13≤63; decide) guard pre
    omega
  by_cases same : b=P.length
  · subst b
    rw [oc.unique guard]
    omega
  obtain ⟨c,hc,fc,big⟩ := oc.root
  by_cases far : B.length ≤ b+v.length
  · have sub := win_sub W (i:=b) (l:=v.length) (j:=G.length) (m:=Y.length)
      (by omega) (by omega) oc.end_le
    have word : W=G++Y++(Y++J) := by simpa only [B,List.append_assoc] using eq
    rw [oc.win,win_of_eq word] at sub
    exact (pass.2 c hc (S47.frac_sub fc sub)).elim
  have w : W=(P++u)++(D++(E++Y++Y))++J := by simpa only [B,G,List.append_assoc] using eq
  have ew := win_of_eq w
  rw [List.length_append] at ew
  have size : B.length-(P.length+u.length)=(D++(E++Y++Y)).length := by
    simp only [List.length_append];omega
  have bound := guard_entry_bound T ax guard oc (by omega) hc fc (K:=B.length) (t:=38)
    (by rw [size,ew];exact side.append short) (by omega) (by rw [eq];simp)
  omega

end BurnsideOdd.Sp12Y
