import BurnsideOdd.Sp12XTwoSep
import BurnsideOdd.Sp12XGuards

namespace BurnsideOdd.Sp12X

open RankCtx RankR Ind S71 S71b S71c GapMid

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem passing_pair_guard {Z A G Y R R' P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449 ≤ n)
    (z : Z=G++Y++Y++R) (a : A=G++Y++Y++R') (pass : Passes (ctxR T) Y)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-137))
    (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ G.length)
    (clear : ∀ W ∈ [Z,A], ∀ i v, OccAt (ctxR T) 63 W i v → i < G.length+2*Y.length →
      i+v.length ≤ G.length) : False := by
  obtain ⟨d,hd,pre,suf,e⟩ := pass.1
  let X := G++(Y++pre)++GapMid.pw d 12
  have py : 0 < Y.length := by
    have pos := ((hyps T (by omega) (by decide) (by omega)).1.root_primitive d hd).length_pos
    rw [← e];simp only [List.length_append,length_pw];omega
  have sx : (ctxR T).Sep (Y++pre) := by
    have hit : GapMid.pw d 12 <:+: Y := ⟨pre,suf,e⟩
    exact ⟨_,d,hd,⟨12,List.infix_refl _⟩,hit.trans (List.prefix_append _ _).isInfix,
      by rw [length_pw];exact le_rfl⟩
  have pref (J : Wd m) : G++Y++Y++J=X++(suf++J) := by
    conv_lhs => enter [1,2];rw [← e]
    simp only [X,List.append_assoc]
  have zz := z.trans (pref R)
  have aa := a.trans (pref R')
  have xlo : G.length < X.length := by simp only [X,List.length_append];omega
  have xhi : X.length ≤ G.length+2*Y.length := by
    have eq := congrArg List.length e
    simp only [X,List.length_append] at eq ⊢
    omega
  rw [zz] at scan turn
  rw [aa] at can
  exact two_separator_guard T spec odd hn rfl sx hd scan can turn (lt_of_le_of_lt before xlo)
    (fun i v ov lt => clear Z (by simp) i v (zz ▸ ov) (lt_of_lt_of_le lt xhi))
    (fun i v ov lt => clear A (by simp) i v (aa ▸ ov) (lt_of_lt_of_le lt xhi))

theorem four_cells_guard {Z A G V R R' P u S : Wd m} {i : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449 ≤ n)
    (short : Short26 (ctxR T) V) (pass : Passes (ctxR T) (V.rotate i))
    (z : Z=G++GapMid.pw (V.rotate i) 4++R) (a : A=G++GapMid.pw (V.rotate i) 4++R')
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-137))
    (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ G.length+(V.rotate i).length) : False := by
  let Y := V.rotate i
  have word : GapMid.pw Y 4=Y++Y++Y++Y := by simp [GapMid.pw,List.append_assoc]
  have spelled (J : Wd m) : G++GapMid.pw Y 4++J=(G++Y)++Y++Y++(Y++J) := by
    simp only [word,List.append_assoc]
  apply passing_pair_guard T spec odd hn (z.trans (spelled R)) (a.trans (spelled R')) pass scan can turn
    (by rwa [List.length_append])
  intro W hW b v hv blt
  obtain ⟨J,eq⟩ : ∃ J, W=G++GapMid.pw Y 4++J := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl | rfl
    · exact ⟨_,z⟩
    · exact ⟨_,a⟩
  rw [List.length_append] at blt ⊢
  by_contra! reach
  have len := hv.end_le
  obtain ⟨c,hc,fc,big⟩ := hv.root
  have fourLen : (GapMid.pw Y 4).length=4*Y.length := length_pw ..
  have long (o : ℕ) (pos : b ≤ o) (endp : o+Y.length ≤ b+v.length) (Yeq : win W o Y.length=Y) : False := by
    have hit := win_sub W pos endp len
    rw [Yeq,hv.win] at hit
    exact pass.2 _ hc (S47.frac_sub fc hit)
  by_cases early : b≤G.length
  · exact long G.length early (by omega) (win_of_eq (S:=Y++Y++Y++J) (by simp only [eq,word,List.append_assoc]))
  by_cases late : G.length+4*Y.length ≤ b+v.length
  · have l : (G++Y++Y++Y).length=G.length+3*Y.length := by simp only [List.length_append];omega
    exact long _ (by rw [l];omega) (by rw [l];omega) (win_of_eq (P:=G++Y++Y++Y) (S:=J)
      (by simp only [eq,word,List.append_assoc]))
  have WL : G.length+4*Y.length ≤ W.length := by rw [eq];simp only [List.length_append,fourLen];omega
  have sub := win_sub W (i:=G.length) (l:=(GapMid.pw Y 4).length) (j:=b) (m:=v.length)
    (by omega) (by omega) (by omega)
  rw [hv.win,win_of_eq eq] at sub
  have small := short _ (show FracPower V (GapMid.pw Y 4) from ⟨5,_,_,(GapMid.pw_rotate V i 4).symm⟩)
    _ hc _ sub fc
  omega

theorem three_cells_guard {P u S D E Y R R' : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449 ≤ n) (pass : Passes (ctxR T) Y)
    (side : S47.Short (ctxR T) 12 D) (short : S47.Short (ctxR T) 38 (E++Y++Y++Y))
    (scan : (P++u++D++E++Y++Y++Y)++R ∈ S47.SCan (ctxR T) ((n:ℚ)-137))
    (can : (P++u++D++E++Y++Y++Y)++R' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) ((P++u++D++E++Y++Y++Y)++R) P u S) : False := by
  let G := P++u++D++E
  let B := G++Y++Y++Y
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have yp : 0<Y.length := by
    obtain ⟨d,hd,hit⟩ := pass.1
    have dp := (ax.root_primitive _ hd).length_pos
    have := hit.length_le
    rw [length_pw] at this
    omega
  have leG : P.length+u.length ≤ G.length := by simp [G,List.length_append]
  have lenB : B.length=G.length+3*Y.length := by simp only [B,List.length_append];omega
  have hcommon : (ctxR T).LongOcc 63 (B++R) P u S := turn.1
  obtain ⟨S',hB'⟩ := L519.longOcc_common_prefix (R':=R') hcommon (by omega)
  apply passing_pair_guard T spec odd hn (Z:=B++R) (A:=B++R') (G:=G) (R:=Y++R) (R':=Y++R')
    (by simp only [B,List.append_assoc]) (by simp only [B,List.append_assoc]) pass scan can turn (by omega)
  intro W hw b v hv lt
  obtain ⟨J,eq,guard⟩ : ∃ J, W=B++J ∧ OccAt (ctxR T) 63 W P.length u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨R,rfl,P,S,hcommon,rfl⟩
    · exact ⟨R',rfl,P,S',hB',rfl⟩
  by_cases early : b < P.length
  · have ord := hv.lt_end ax (by change 13≤63;decide) guard early
    omega
  by_cases atP : b=P.length
  · subst b; have same := hv.unique guard;rw [same];exact leG
  obtain ⟨c,hc,fc,big⟩ := hv.root
  by_cases past : B.length ≤ b+v.length
  · have l : (G++Y++Y).length=G.length+2*Y.length := by simp only [List.length_append];omega
    have sub := win_sub W (i:=b) (l:=v.length) (j:=(G++Y++Y).length) (m:=Y.length)
      (by omega) (by omega) hv.end_le
    have wy := win_of_eq (P:=G++Y++Y) (w:=Y) (S:=J) eq
    rw [wy,hv.win] at sub
    exact False.elim (pass.2 _ hc (S47.frac_sub fc sub))
  have winEq : win W (P.length+u.length) (B.length-(P.length+u.length))=D++(E++Y++Y++Y) := by
    have e : B=(P++u)++(D++(E++Y++Y++Y)) := by simp only [B,G,List.append_assoc]
    have l : B.length-(P.length+u.length)=(D++(E++Y++Y++Y)).length := by rw [e];simp only [List.length_append];omega
    rw [l,← List.length_append]
    apply win_of_eq (S:=J)
    rw [eq,e]
  have small := guard_entry_bound T ax guard hv (by omega) hc fc
    (K:=B.length) (winEq ▸ side.append short) (by omega) (by rw [eq];simp)
  omega

end BurnsideOdd.Sp12X
