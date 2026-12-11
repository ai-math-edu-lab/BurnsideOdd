import BurnsideOdd.Tau11.LayoutUnprepared_anch_core
import BurnsideOdd.Tau11.LayoutKernel_decide
import BurnsideOdd.Sp12AZOnD
import BurnsideOdd.Sp12AZCross
import BurnsideOdd.Sp12AZMix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLUnprep

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12C Sp12D

section Words
variable {α : Type*} {C : RankCtx α}

theorem line_split11u (hC : C.Axioms) (tau : C.τ = 11) {c b u : List α} (hc : c ∈ C.Root)
    (hb : b ∈ C.Root) (fc : FracPower c u) (fb : FracPower b u) :
    (∃ k, b = c.rotate k) ∨
      (u.length + 1 < c.length + b.length ∧ (11 * c.length ≤ u.length → b.length < 11 * c.length)) := by
  have cpos := (hC.root_primitive c hc).length_pos
  by_cases hl : c.length + b.length - Nat.gcd c.length b.length ≤ u.length
  · exact Or.inl (common_frac_power (hC.root_primitive c hc) (hC.root_primitive b hb) fc fb hl)
  · right
    have g := Nat.gcd_pos_of_pos_left b.length cpos
    have gl := Nat.gcd_le_left b.length cpos
    refine ⟨by omega, fun h12 => ?_⟩
    obtain ⟨r, hr⟩ := fc.letters
    let c' := c.rotate r
    have cl : c'.length = c.length := List.length_rotate _ _
    have sub : GapMid.pw c' 11 <:+: u := by
      apply S71b.infix_of_getElem (o:=0)
      · simp only [Nat.zero_add, length_pw, cl]; exact h12
      · intro i hi
        simp only [Nat.zero_add]
        have hi' : i < 11 * c'.length := by simpa only [length_pw] using hi
        rw [hr i (by rw [cl] at hi'; omega), S71.getElem?_pow hi']
        exact BurnsideOdd.pw_rotate cpos r i
    have := length_lt_of_cor_4_6 (τ := 11) (a := c') (B := b)
      (fun k h => by
        have := hC.cor_4_6 c' (hC.root_rotate c hc r) _ (hC.root_rotate b hb k)
        rw [tau] at this; exact this h)
      (S71.fracPower_infix fb sub)
    rwa [cl] at this

theorem line_overlap11 (hC : C.Axioms) (tau : C.τ = 11) {c b u : List α} (hc : c ∈ C.Root)
    (hb : b ∈ C.Root) (fc : FracPower c u) (fb : FracPower b u)
    (nrot : ∀ k, c ≠ b.rotate k) : u.length < 12 * b.length := by
  rcases line_split11u hC tau hb hc fb fc with ⟨k, e⟩ | ⟨h1, h2⟩
  · exact absurd e (nrot k)
  · by_contra! big
    have := h2 (by omega)
    omega

end Words

section Tow
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))

theorem read_le11 {W U tail v c : Wd m} {b : ℕ} (spell : W=U++tail)
    (occ : OccAt (ctxR T) 58 W b v) (before : b<U.length) (hc : c ∈ (ctxR T).Root)
    (fc : FracPower c v) (nr : ¬ Reads34 (ctxR T) U tail) :
    b+v.length ≤ U.length+34*c.length := by
  by_contra! big
  apply nr
  have ew := occ.end_le
  have size : W.length=U.length+tail.length := by rw [spell,List.length_append]
  have ne : U≠[] := by rintro rfl;simp at before
  let z := U.getLast ne
  have uz : U=U.dropLast++[z] := (List.dropLast_append_getLast ne).symm
  have ul := congrArg List.length uz
  simp only [List.length_append,List.length_singleton] at ul
  let j := b+v.length-U.length
  have jp : 34*c.length < j := by dsimp [j];omega
  have jl : j≤tail.length := by dsimp [j];omega
  refine ⟨c,hc,z,U.dropLast,j,uz,jl,jp,?_⟩
  have w : W=U.dropLast++([z]++tail.take j)++tail.drop j := by
    rw [spell];conv_lhs => rw [uz]
    simp only [List.append_assoc,List.take_append_drop]
  apply S47.frac_sub fc
  rw [← win_of_eq w,← occ.win]
  exact win_sub W (by omega) (by simp only [List.length_append,List.length_singleton,List.length_take];dsimp [j];omega) ew

theorem off_len11 (hn : 413 ≤ n) {A L D tail u hq b : Wd m} {g q : ℕ}
    (og : OccAt (ctxR T) 58 A g u) (ov : OccAt (ctxR T) 58 A q hq) (lt : g < q)
    (hb : b ∈ (ctxR T).Root) (fb : FracPower b hq)
    (hA : A = L++D++tail) (qL : q < L.length) (gL : g+u.length ≤ L.length)
    (sh : S47.Short (ctxR T) 24 (seg A (g+u.length) L.length))
    (sD : S47.Short (ctxR T) 11 D) (nr : ¬ Reads34 (ctxR T) (L++D) tail) :
    hq.length < 81*b.length := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨gr,hgr,fgr,-⟩ := og.root
  have ov1 := og.overlap ax ov lt hgr fgr hb fb
  rw [ctxR_τ] at ov1
  have mn := Nat.mul_le_mul_left 12 (Nat.min_le_right gr.length b.length)
  have ew := ov.end_le
  have Al : A.length = L.length+D.length+tail.length := by rw [hA]; simp only [List.length_append]
  let e := q+hq.length
  have hseg : seg A q e = hq := by
    rw [L718.seg_eq_win, show e-q = hq.length by dsimp [e]; omega]; exact ov.win
  have fsub {i j : ℕ} (hi : q ≤ i) (hj : j ≤ e) : FracPower b (seg A i j) :=
    S47.frac_sub fb (hseg ▸ seg_sub A hi hj)
  let c1 := max q (g+u.length)
  have p24 {j : ℕ} (hj : j ≤ e) (hjL : j ≤ L.length) (hc : c1 ≤ j) : j-c1 < 24*b.length := by
    have := sh b hb (seg A c1 j) (seg_sub A (le_max_right _ _) hjL) (fsub (le_max_left _ _) hj)
    rwa [GapMid.length_seg A hc (by omega)] at this
  have hD : seg A L.length (L.length+D.length) = D := GapMid.seg_eq hA
  by_cases eL : e ≤ L.length
  · by_cases ce : c1 ≤ e
    · have := p24 le_rfl eL ce
      dsimp [c1, e] at this ce; omega
    · dsimp [c1, e] at ce; omega
  · have h1 := p24 (j:=L.length) (by omega) le_rfl (by dsimp [c1]; omega)
    by_cases eD : e ≤ L.length+D.length
    · have := sD b hb (seg A L.length e) (hD ▸ seg_sub A le_rfl eD) (fsub (by omega) le_rfl)
      rw [GapMid.length_seg A (by omega) (by omega)] at this
      dsimp [c1, e] at h1 this eL; omega
    · have h2 := sD b hb D (List.infix_refl _) (hD ▸ fsub (by omega) (by omega))
      have h3 := read_le11 T (U:=L++D) (by rw [hA]) ov (by simp only [List.length_append]; omega)
        hb fb nr
      simp only [List.length_append] at h3
      dsimp [c1, e] at h1 eL; omega

def OffC11 (A : Wd m) (q : ℕ) : Prop :=
  ∀ u B, ((TState.ofWord (ctxR T) 58 A).sys (ctxR T)).Side [] q u B → u.length < 81 * B
def OnC11 (A : Wd m) (g q : ℕ) : Prop :=
  ∀ u B, ((TState.ofWord (ctxR T) 58 A).sys (ctxR T)).Side [g] q u B → u.length < 81 * B

theorem offC_of11 (hn : 413 ≤ n) {A L D tail u : Wd m} {g q : ℕ} (H : (ctxR T).WordHyp 58 A)
    (og : OccAt (ctxR T) 58 A g u) (lt : g < q)
    (hA : A = L++D++tail) (qL : q < L.length) (gL : g+u.length ≤ L.length)
    (sh : S47.Short (ctxR T) 24 (seg A (g+u.length) L.length))
    (sD : S47.Short (ctxR T) 11 D) (nr : ¬ Reads34 (ctxR T) (L++D) tail) : OffC11 T A q := by
  intro z B side
  obtain ⟨P,x,k',y,S,b,o,hz,hB⟩ := (TState.side_of_not_mem (List.not_mem_nil)).mp side
  have o' : (TState.ofWord (ctxR T) 58 A).Occ (ctxR T) q P x k' y S b := o
  obtain ⟨-,hb,fb,-⟩ := occAux_data _ _ _ o'
  obtain ⟨pl,lo⟩ := TState.ofWord_occ ((hyps T (by omega) (by decide) (by omega)).1) H o'
  rw [hz, hB]
  exact off_len11 T hn og ⟨P,S,lo,pl⟩ lt hb fb hA qL gL sh sD nr

theorem retained_len11 (hn : 413 ≤ n) {A L D tail hq b : Wd m} {q pp : ℕ}
    (ov : OccAt (ctxR T) 58 A q hq) (hb : b ∈ (ctxR T).Root) (fb : FracPower b hq)
    (hA : A = L++D++tail) (qL : q < L.length) (ppL : pp ≤ L.length)
    (sh : S47.Short (ctxR T) 13 (seg A pp L.length))
    (sD : S47.Short (ctxR T) 11 D) (nr : ¬ Reads34 (ctxR T) (L++D) tail) :
    q + hq.length - max q pp < 58*b.length := by
  have ew := ov.end_le
  have Al : A.length = L.length+D.length+tail.length := by rw [hA]; simp only [List.length_append]
  let e := q+hq.length
  have hseg : seg A q e = hq := by
    rw [L718.seg_eq_win, show e-q = hq.length by dsimp [e]; omega]; exact ov.win
  have fsub {i j : ℕ} (hi : q ≤ i) (hj : j ≤ e) : FracPower b (seg A i j) :=
    S47.frac_sub fb (hseg ▸ seg_sub A hi hj)
  let c1 := max q pp
  have pUpper {j : ℕ} (hj : j ≤ e) (hjL : j ≤ L.length) (hc : c1 ≤ j) : j-c1 < 13*b.length := by
    have := sh b hb (seg A c1 j) (seg_sub A (le_max_right _ _) hjL) (fsub (le_max_left _ _) hj)
    rwa [GapMid.length_seg A hc (by omega)] at this
  have hD : seg A L.length (L.length+D.length) = D := GapMid.seg_eq hA
  have bp := (((hyps T (by omega) (by decide) (by omega)).1).root_primitive b hb).length_pos
  by_cases eL : e ≤ L.length
  · by_cases ce : c1 ≤ e
    · have := pUpper le_rfl eL ce
      dsimp [c1, e] at this ce ⊢; omega
    · dsimp [c1, e] at ce ⊢; omega
  · have h1 := pUpper (j:=L.length) (by omega) le_rfl (by dsimp [c1]; omega)
    by_cases eD : e ≤ L.length+D.length
    · have := sD b hb (seg A L.length e) (hD ▸ seg_sub A le_rfl eD) (fsub (by omega) le_rfl)
      rw [GapMid.length_seg A (by omega) (by omega)] at this
      dsimp [c1, e] at h1 this eL ⊢; omega
    · have h2 := sD b hb D (List.infix_refl _) (hD ▸ fsub (by omega) (by omega))
      have h3 := read_le11 T (U:=L++D) (by rw [hA]) ov (by simp only [List.length_append]; omega)
        hb fb nr
      simp only [List.length_append] at h3
      dsimp [c1, e] at h1 eL ⊢; omega

def GuardSpell11 (W : Wd m) (g cut : ℕ) : Prop :=
  ∃ a u v L R L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : Wd m,
    (ctxR T).LongOcc 58 W L u R ∧ L.length = g ∧ a ∈ (ctxR T).Root ∧ (ctxR T).IsCompl a u v ∧
    (ctxR T).τ * a.length ≤ u.length ∧ u.length < (ctxR T).n * a.length ∧
    (ctxR T).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧ ((ctxR T).τ + 1) * a.length ≤ v'.length ∧
    ((TState.ofWord (ctxR T) 58 W).run (ctxR T) [g]).word = L' ++ D₃ ++ v' ++ E₃ ++ R' ∧
    cut ≤ L.length + u.length + E₂.length

theorem left_le11 {P x x₀ k y S : Wd m} {Q : Wd m} (hM : (ctxR T).MaxOcc P (x ++ k ++ y) S)
    (hQ : Q = P ++ x) (hx₀ : x₀ <:+ Q) (hf : (ctxR T).IsFrac (x₀ ++ k ++ y)) :
    x₀.length ≤ x.length := by
  by_contra! big
  have hxQ : x <:+ Q := by rw [hQ]; exact List.suffix_append _ _
  have hs : x <:+ x₀ := List.suffix_of_suffix_length_le hxQ hx₀ big.le
  obtain ⟨c, hc⟩ := hs
  obtain ⟨P₀, hP₀⟩ := hx₀
  have hP : P = P₀ ++ c := by
    have : P₀ ++ c ++ x = P ++ x := by rw [← hQ, ← hP₀, ← hc, List.append_assoc]
    exact (List.append_cancel_right this).symm
  have hne : c ≠ [] := by
    rintro rfl; simp at hc; rw [← hc] at big; omega
  have := (hM.2 c [] P₀ S hP (by simp) (by rw [← hc] at hf; simpa only [List.append_nil, List.append_assoc] using hf)).1
  exact hne this

theorem onC_of_spell11 (hn : 413 ≤ n) {W : Wd m} (H : (ctxR T).WordHyp 58 W) {g q cut : ℕ}
    (hgq : succOf g (TState.ofWord (ctxR T) 58 W).labels = some q)
    (sp : GuardSpell11 T W g cut) (off : OffC11 T W q)
    (ret : ∀ hq, OccAt (ctxR T) 58 W q hq → ∀ b ∈ (ctxR T).Root, FracPower b hq →
      q + hq.length - max q cut < 58 * b.length) :
    OnC11 T W g q := by
  intro z B side
  have K := ctxR_std T (by decide) (by omega)
  have hC := K.ax
  have hs := TState.ofWord_invG K.ax H
  have hnd := TState.ofWord_nodup K.ax H
  obtain ⟨a, u, v, L, R, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', lo, hLg, ha, hv, h1, h2, T2, hv', hword,
    hcut⟩ := sp
  have hqg : q ≠ g := (succOf_ne _ hnd hgq).symm
  obtain ⟨P, x, k₀, y, S, b, o⟩ := TState.occ_exists hs (succOf_mem _ hgq)
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ o
  obtain ⟨pq, lq⟩ := TState.ofWord_occ K.ax H o
  obtain ⟨-, xg, kg, yg, bg, eu, og⟩ := TState.ofWord_occ_of_long K.ax H lo
  rw [hLg] at og
  obtain ⟨N₁, hsep, hR⟩ := Sp12AZ.gap_sep hC hs hnd hgq og o
  have wW := lo.1
  have wq := lq.1
  have hPx : P ++ x = (L ++ u) ++ N₁ := by
    have h1 : W = (P ++ x) ++ (k₀ ++ y ++ S) := by rw [wq]; simp only [List.append_assoc]
    have h2 : W = ((L ++ u) ++ N₁) ++ (k₀ ++ y ++ S) := by rw [wW, hR]; simp only [List.append_assoc]
    have e : (P ++ x) ++ (k₀ ++ y ++ S) = ((L ++ u) ++ N₁) ++ (k₀ ++ y ++ S) := by rw [← h1, ← h2]
    exact List.append_cancel_right e
  have hA : L ++ u ++ R ∈ (ctxR T).Can := by rw [← wW]; exact H.can
  obtain ⟨Mr, -, hN, hR', P'', x'', hB, hMn, -, -, alt⟩ :=
    hC.update_right ha hA lo.2.1 hv h1 h2 T2 hv' hR hsep hM hPx hb hfb hkb K.Sle
  have w₂ : ((TState.ofWord (ctxR T) 58 W).run (ctxR T) [g]).word = P'' ++ (x'' ++ k₀ ++ y) ++ S := by
    rw [hword, hR']
    have := congrArg (· ++ (k₀ ++ y ++ S)) hB
    simp only [List.append_assoc] at this ⊢
    exact this
  have core : ∀ P' x' k' y' S' b', ((TState.ofWord (ctxR T) 58 W).run (ctxR T) [g]).Occ (ctxR T) q P' x' k' y' S' b' →
      k' = k₀ ∧ (P' ++ x').length = (P'' ++ x'').length := by
    intro P' x' k' y' S' b' o'
    obtain ⟨e1, e2⟩ := Sp12AZ.step_core_pos hnd hgq o o'
    refine ⟨e1, ?_⟩
    have := congrArg List.length w₂
    simp only [List.length_append] at this e2 ⊢
    omega
  have hz := Sp12AZ.side_turned_eq (b := b) hC hqg side hMn w₂ core
  have nq : q ∉ [g] := by simp [hqg]
  obtain ⟨P₁, x₁, y₁, S₁, b₁, o₁, hz₁, hB₁⟩ :=
    TState.side_occ_data hC K.S1 K.Sle K.τS hs (List.nodup_singleton g) nq o side
  obtain ⟨Pr, xr, yr, Sr, br, hor, hbr, -⟩ := TState.occ_run hC K.S1 K.Sle K.τS (List.nodup_singleton g) nq _ hs o
  obtain ⟨-, -, -, -, -, hbl⟩ := TState.occ_unique hC hor o₁
  obtain ⟨-, hb₁, fb₁, -⟩ := occAux_data _ _ _ o₁
  have bl : b₁.length = b.length := hbl.trans hbr
  have fz : FracPower b₁ (x'' ++ k₀ ++ y) := by rw [← hz, hz₁]; exact fb₁
  rw [hz, hB₁]
  have offl : (x ++ k₀ ++ y).length < 81 * b.length :=
    off _ _ ((TState.side_of_not_mem (List.not_mem_nil)).mpr ⟨P, x, k₀, y, S, b, o, rfl, rfl⟩)
  have Ql : (P ++ x).length = (L ++ u ++ N₁).length := by rw [hPx]
  simp only [List.length_append] at Ql
  have bpos := (hC.root_primitive b hb).length_pos
  rcases alt with ⟨B', -, hMr⟩ | ⟨Y, hx'', hY⟩
  · have hsuf : x'' <:+ P ++ x := by
      rw [hPx, hN, hMr]; exact ⟨L ++ u ++ E₂ ++ B', by simp only [List.append_assoc]⟩
    have := left_le11 T hM rfl hsuf ⟨b₁, hb₁, fz⟩
    simp only [List.length_append] at offl ⊢
    omega
  · subst hx''
    have fMr : FracPower b₁ (Mr ++ k₀ ++ y) := S47.frac_sub fz ⟨Y, [], by simp only [List.append_assoc, List.append_nil]⟩
    have hsuf : Mr <:+ P ++ x := by
      rw [hPx, hN]; exact ⟨L ++ u ++ E₂, by simp only [List.append_assoc]⟩
    have mle := left_le11 T hM rfl hsuf ⟨b₁, hb₁, fMr⟩
    have Nl : N₁.length = E₂.length + Mr.length := by rw [hN, List.length_append]
    have r63 := ret (x ++ k₀ ++ y) ⟨P, S, lq, pq⟩ b hb hfb
    simp only [List.length_append] at r63
    have mr63 : Mr.length + k₀.length + y.length < 58 * b.length := by omega
    have sE₃ : S47.Short (ctxR T) 11 E₃ :=
      FinWide.sideBit_short hC (by change 1 ≤ 11; decide) le_rfl
        (Or.inr ⟨E₃, ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩, List.infix_refl _⟩)
    have yb : Y.length < 23 * b.length := by
      rcases hY with ⟨as, hE₃⟩ | ⟨cs, bs, hYb, hvc, hcs⟩
      · have := sE₃ b₁ hb₁ Y ⟨as, [], by rw [hE₃, List.append_nil]⟩
          (S47.frac_sub fz ⟨[], Mr ++ k₀ ++ y, by simp only [List.nil_append, List.append_assoc]⟩)
        omega
      · subst hYb
        have fE : FracPower b₁ E₃ := S47.frac_sub fz ⟨bs, Mr ++ k₀ ++ y, by simp only [List.append_assoc]⟩
        have hE := sE₃ b₁ hb₁ E₃ (List.infix_refl _) fE
        have fbs : FracPower b₁ bs := S47.frac_sub fz ⟨[], E₃ ++ Mr ++ k₀ ++ y, by simp only [List.nil_append, List.append_assoc]⟩
        obtain ⟨w', hw', hvw⟩ := hv
        have fw : FracPower a w' := ⟨(ctxR T).n, u, [], by rw [List.append_nil]; exact hw'⟩
        have fv : FracPower (winv (ctxR T).inv a) v := by rw [hvw]; exact fracPower_winv _ fw
        have fv' : FracPower (winv (ctxR T).inv a) v' := S47.frac_sub fv ⟨D₂, E₁, T2.hv.symm⟩
        have he := hC.root_inv a ha
        have fcb : FracPower (winv (ctxR T).inv a) (cs ++ bs) := by rw [← hvc]; exact fv'
        have bsl : bs.length < 12 * b₁.length := by
          by_cases hrot : ∃ j, winv (ctxR T).inv a = b₁.rotate j
          · obtain ⟨j, hj⟩ := hrot
            have el : (winv (ctxR T).inv a).length = b₁.length := by rw [hj, List.length_rotate]
            by_contra! big
            have ne : cs ≠ [] := hcs
            have cz : cs = cs.dropLast ++ [cs.getLast ne] := (List.dropLast_append_getLast ne).symm
            have f1 : FracPower (winv (ctxR T).inv a) ([cs.getLast ne] ++ bs) :=
              S47.frac_sub fcb ⟨cs.dropLast, [], by rw [List.append_nil]; (conv_rhs => rw [cz]); simp only [List.append_assoc]⟩
            have f2 : FracPower b₁ (bs ++ (E₃ ++ Mr ++ k₀ ++ y)) := by
              simpa only [List.append_assoc] using fz
            have gl := S47.frac_glue (by have := (hC.root_primitive _ he).length_pos; omega) el f1 f2
              (by rw [el]; omega)
            have hP'' : P'' = (L' ++ D₃ ++ cs.dropLast) ++ [cs.getLast ne] := by
              have e : (L' ++ D₃ ++ cs) ++ (bs ++ E₃ ++ Mr) = P'' ++ (bs ++ E₃ ++ Mr) := by
                rw [← hB, hvc]; simp only [List.append_assoc]
              have := List.append_cancel_right e
              rw [← this]; (conv_lhs => rw [cz]); simp only [List.append_assoc]
            have := (hMn.2 [cs.getLast ne] [] (L' ++ D₃ ++ cs.dropLast) S hP'' (by simp)
              ⟨_, he, by simpa only [List.append_assoc, List.append_nil] using gl⟩).1
            simp at this
          · push Not at hrot
            exact line_overlap11 hC rfl he hb₁ (S47.frac_sub fcb ⟨cs, [], by simp⟩) fbs hrot
        simp only [List.length_append]
        omega
    simp only [List.length_append]
    omega

theorem keep_after_core11 (hn : 413 ≤ n) {A Pre Y w G a P u S' : Wd m} {q : ℕ}
    (D : PatD (ctxR T) Y w G a) (H : (ctxR T).WordHyp 58 A) (frame : Pre++w <+: A)
    (og : (ctxR T).LongOcc 58 A P u S') (bf : P.length+u.length ≤ Pre.length)
    (succ : succOf P.length (TState.ofWord (ctxR T) 58 A).labels = some q)
    (after : Pre.length+w.length ≤ q) : CLK7.Keep11 (ctxR T) A P.length q := by
  have K := ctxR_std T (by decide) (by omega)
  obtain ⟨R,hR⟩ := frame
  have e0 : Pat Y w 0 = w := by
    simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  have hW : A = Pre++Pat Y w 0++R := by rw [e0]; exact hR.symm
  obtain ⟨v,ov⟩ := OccAt.of_label K.ax H (succOf_mem _ succ)
  have qe := ov.end_le
  have sep' := sep_win (show (ctxR T).S≤(ctxR T).τ from le_rfl) D (K:=0) (i:=0) le_rfl hW
    (lo:=P.length+u.length) (by omega) (hi':=q) (by omega) (by omega)
  obtain ⟨Q,Sq,oq,rfl⟩ := ov
  obtain ⟨_,x,k₀,y₀,b,eu,ou⟩ := TState.ofWord_occ_of_long K.ax H og
  obtain ⟨_,x',k',y',b',ev,ov⟩ := TState.ofWord_occ_of_long K.ax H oq
  rw [eu] at sep'
  exact (TState.sep_inert_kept K.ax K.S1 K.Sle K.τS (TState.ofWord_invG K.ax H)
    (TState.ofWord_nodup K.ax H) succ ou ov sep' (h71_gap_split K.ax H ou ov (by rw [←eu];omega))).1

theorem too_short11 (hn : 413 ≤ n) {A P u S' v : Wd m} {q K : ℕ}
    (og : (ctxR T).LongOcc 58 A P u S') (ov : OccAt (ctxR T) 58 A q v) (lt : P.length < q)
    (sh : S47.Short (ctxR T) 24 (seg A (P.length+u.length) K)) (hend : q+v.length ≤ K)
    (hK : K ≤ A.length) : False := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨f,hf,ff,big⟩ := ov.root
  rw [L718.seg_eq_win] at sh
  have := guard_entry_bound11 T ax ⟨P,S',og,rfl⟩ ov lt hf ff sh hend hK
  omega

end Tow
end BurnsideOdd.CLUnprep
