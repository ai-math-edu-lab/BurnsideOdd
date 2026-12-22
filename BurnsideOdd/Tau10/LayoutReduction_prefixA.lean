import BurnsideOdd.Tau10.WindowLayout_guard
import BurnsideOdd.Tau10.WindowLayout_branches
import BurnsideOdd.Tau10.WindowLayout_stream

namespace BurnsideOdd.LayoutReduction

open RankR RankCtx Ind GapMid Sp12C L510 S71 S71b S71c S71d RunCls Loc4 Sp12X

theorem prefix_guard10 {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 10)
    (sep : (ctxR T).Sep F) (hd : d ∈ (ctxR T).Root)
    (scan : X++R ∈ S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : X++R' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) (X++R) P u S) (before : P.length < X.length)
    (clear₁ : ∀ i v, OccAt (ctxR T) 53 (X++R) i v → i<X.length → i+v.length ≤ U.length)
    (clear₂ : ∀ i v, OccAt (ctxR T) 53 (X++R') i v → i<X.length → i+v.length ≤ U.length) : False := by
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-115+74 ≤ n; linarith) scan
  obtain ⟨H',fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec k) spec odd (by decide) hn can
  have decision := WindowGuard.two_separator_decision10 T hn eq sep hd H H' turn.1 before clear₁ clear₂
  have win := decision.mp turn.2
  rw [fixed] at win
  exact List.not_mem_nil win

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem prefix_pair_hit10 {Y w G a H Z A P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n)
    (D : PatD (ctxR T) Y w G a) {K j : ℕ} (hj : j+1 ≤ K)
    (prefixZ : H ++ Pat Y w K <+: Z) (prefixA : H ++ Pat Y w K <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-115)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ H.length+j*Y.length) :
    ∃ W ∈ [Z,A], ∃ b v, OccAt (ctxR T) 53 W b v ∧
      b < H.length+(j+1)*Y.length+w.length ∧ H.length+j*Y.length < b+v.length := by
  classical
  by_contra! no
  obtain ⟨r,e⟩ := prefixZ
  obtain ⟨r',e'⟩ := prefixA
  obtain ⟨t,split⟩ := Inert.pat_window (Pre:=H) (R:=([] : Wd m)) D.eq hj
    (show H ++ Pat Y w K = H ++ Pat Y w K ++ [] by simp)
  obtain ⟨l,s,hpow⟩ := D.pow
  let U := H ++ GapMid.pw Y j
  let F := Y ++ l
  let B := U ++ F ++ GapMid.pw a 10
  have fac : H ++ Pat Y w K = B ++ (s++t) := by
    rw [split, show Pat Y w 1=Y++w by simp [Pat,GapMid.pw], ← hpow]
    simp only [B,F,U,List.append_assoc]; rfl
  have se : (ctxR T).Sep F := by
    apply sep_mono (Blk.sep_of_pow (C:=ctxR T) (show (ctxR T).S ≤ (ctxR T).τ from le_rfl) D.root (G₀:=l) (G₁:=s))
    change l ++ _ ++ s <:+: Y ++ l
    rw [hpow, D.eq]
    exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix
  have z : Z=B++((s++t)++r) := by rw [← e,fac,List.append_assoc]
  have a' : A=B++((s++t)++r') := by rw [← e',fac,List.append_assoc]
  have ul : U.length=H.length+j*Y.length := by simp [U]
  have wl := congrArg List.length hpow
  simp only [List.length_append,length_flatten_replicate,ctxR_τ] at wl
  have bl : B.length = U.length+Y.length+l.length+10*a.length := by
    simp only [B,F,List.length_append,length_pw]; omega
  have ap := ((hyps T (by omega) (by decide) (by omega)).1.root_primitive a D.root).length_pos
  rw [z] at scan turn
  rw [a'] at can
  apply prefix_guard10 T spec odd hn (X:=B) rfl se D.root scan can turn (by omega)
  · intro i v o hi
    have h := no Z (by simp) i v (z ▸ o) (by rw [Nat.succ_mul];omega)
    omega
  · intro i v o hi
    have h := no A (by simp) i v (a' ▸ o) (by rw [Nat.succ_mul];omega)
    omega

theorem six_marks10 {Y w G a H Z A P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n)
    (D : PatD (ctxR T) Y w G a) (short : S47.Short (ctxR T) 53 (Pat Y w 5))
    (prefixZ : H ++ Pat Y w 5 <+: Z) (prefixA : H ++ Pat Y w 5 <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-115)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ H.length) : False := by
  obtain ⟨W,hW,b,v,occ,lo,hi⟩ := prefix_pair_hit10 T spec odd hn D (j:=2) (by decide)
    prefixZ prefixA scan can turn (by omega)
  have pre : H ++ Pat Y w 5 <+: W := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl|rfl <;> assumption
  obtain ⟨r,eq⟩ := pre
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have wt := D.t_le
  have wy := D.w_le
  by_cases early : b ≤ H.length
  · have := Loc4.occ_leftK ax D (by decide : 1≤5) eq.symm occ early
    omega
  by_cases late : H.length+(5*Y.length+w.length) ≤ b+v.length
  · have := Inert.occ_rightK ax D eq.symm occ (by omega) late
    omega
  obtain ⟨c,hc,fc,big⟩ := occ.root
  have hit := win_sub W (i:=H.length) (l:=(Pat Y w 5).length) (j:=b) (m:=v.length)
    (by omega) (by rw [length_pat];omega) (by rw [← eq];simp)
  rw [occ.win, win_of_eq eq.symm] at hit
  exact (Nat.not_lt_of_le big) (short c hc v hit fc)

theorem prefix_passing_pair10 {Z A G Y R R' P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n)
    (z : Z=G++Y++Y++R) (a : A=G++Y++Y++R') (pass : WindowBranches.Passes (ctxR T) Y)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ G.length)
    (clear : ∀ W ∈ [Z,A], ∀ i v, OccAt (ctxR T) 53 W i v → i < G.length+2*Y.length →
      i+v.length ≤ G.length) : False := by
  obtain ⟨d,hd,pre,suf,e⟩ := pass.1
  let X := G++(Y++pre)++GapMid.pw d 10
  have py : 0 < Y.length := by
    have pos := ((hyps T (by omega) (by decide) (by omega)).1.root_primitive d hd).length_pos
    rw [← e];simp only [List.length_append,length_pw];omega
  have sx : (ctxR T).Sep (Y++pre) := by
    have hit : GapMid.pw d 10 <:+: Y := ⟨pre,suf,e⟩
    exact ⟨_,d,hd,⟨10,List.infix_refl _⟩,hit.trans (List.prefix_append _ _).isInfix,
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
  exact prefix_guard10 T spec odd hn rfl sx hd scan can turn (lt_of_le_of_lt before xlo)
    (fun i v ov lt => clear Z (by simp) i v (zz ▸ ov) (lt_of_lt_of_le lt xhi))
    (fun i v ov lt => clear A (by simp) i v (aa ▸ ov) (lt_of_lt_of_le lt xhi))

theorem four_cells10 {Z A G V R R' P u S : Wd m} {i : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n)
    (short : ∀ W, FracPower V W → S47.Short (ctxR T) 53 W) (pass : WindowBranches.Passes (ctxR T) (V.rotate i))
    (z : Z=G++GapMid.pw (V.rotate i) 4++R) (a : A=G++GapMid.pw (V.rotate i) 4++R')
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ G.length+(V.rotate i).length) : False := by
  let Y := V.rotate i
  have word : GapMid.pw Y 4=Y++Y++Y++Y := by simp [GapMid.pw,List.append_assoc]
  have spelled (J : Wd m) : G++GapMid.pw Y 4++J=(G++Y)++Y++Y++(Y++J) := by
    simp only [word,List.append_assoc]
  apply prefix_passing_pair10 T spec odd hn (z.trans (spelled R)) (a.trans (spelled R')) pass scan can turn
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

end BurnsideOdd.LayoutReduction
