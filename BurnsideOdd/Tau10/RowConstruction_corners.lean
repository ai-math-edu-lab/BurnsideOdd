import BurnsideOdd.Tau10.RowConstruction_decision
import BurnsideOdd.Tau10.RowConstruction_kread

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12C Sp12D Sp12U Sp12AZ

variable {α : Type*} {C : RankCtx α}

theorem line_overlap10 (hC : C.Axioms) (tau : C.τ = 10) {c b u : List α} (hc : c ∈ C.Root)
    (hb : b ∈ C.Root) (fc : FracPower c u) (fb : FracPower b u)
    (nrot : ∀ k, c ≠ b.rotate k) : u.length < 11 * b.length := by
  rcases line_split10 hC tau hb hc fb fc with ⟨k, e⟩ | ⟨h1, h2⟩
  · exact absurd e (nrot k)
  · by_contra! big
    have := h2 (by omega)
    omega

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

def OffC10 (A : Wd m) (q : ℕ) : Prop :=
  ∀ u B, ((TState.ofWord (ctxR T) 53 A).sys (ctxR T)).Side [] q u B → u.length < 74 * B

def OnC10 (A : Wd m) (g q : ℕ) : Prop :=
  ∀ u B, ((TState.ofWord (ctxR T) 53 A).sys (ctxR T)).Side [g] q u B → u.length < 74 * B

def GuardSpell10 (W : Wd m) (g cut : ℕ) : Prop :=
  ∃ a u v L R L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : Wd m,
    (ctxR T).LongOcc 53 W L u R ∧ L.length = g ∧ a ∈ (ctxR T).Root ∧ (ctxR T).IsCompl a u v ∧
    (ctxR T).τ * a.length ≤ u.length ∧ u.length < (ctxR T).n * a.length ∧
    (ctxR T).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧ ((ctxR T).τ + 1) * a.length ≤ v'.length ∧
    ((TState.ofWord (ctxR T) 53 W).run (ctxR T) [g]).word = L' ++ D₃ ++ v' ++ E₃ ++ R' ∧
    cut ≤ L.length + u.length + E₂.length

theorem left_le10 {P x x₀ k y S : Wd m} {Q : Wd m} (hM : (ctxR T).MaxOcc P (x ++ k ++ y) S)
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

theorem onC_of_spell10 (hn : 377 ≤ n) {W : Wd m} (H : (ctxR T).WordHyp 53 W) {g q cut : ℕ}
    (hgq : succOf g (TState.ofWord (ctxR T) 53 W).labels = some q)
    (sp : GuardSpell10 T W g cut) (off : OffC10 T W q)
    (ret : ∀ hq, OccAt (ctxR T) 53 W q hq → ∀ b ∈ (ctxR T).Root, FracPower b hq →
      q + hq.length - max q cut < 53 * b.length) :
    OnC10 T W g q := by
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
  have w₂ : ((TState.ofWord (ctxR T) 53 W).run (ctxR T) [g]).word = P'' ++ (x'' ++ k₀ ++ y) ++ S := by
    rw [hword, hR']
    have := congrArg (· ++ (k₀ ++ y ++ S)) hB
    simp only [List.append_assoc] at this ⊢
    exact this
  have core : ∀ P' x' k' y' S' b', ((TState.ofWord (ctxR T) 53 W).run (ctxR T) [g]).Occ (ctxR T) q P' x' k' y' S' b' →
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
  have offl : (x ++ k₀ ++ y).length < 74 * b.length :=
    off _ _ ((TState.side_of_not_mem (List.not_mem_nil)).mpr ⟨P, x, k₀, y, S, b, o, rfl, rfl⟩)
  have Ql : (P ++ x).length = (L ++ u ++ N₁).length := by rw [hPx]
  simp only [List.length_append] at Ql
  have bpos := (hC.root_primitive b hb).length_pos
  rcases alt with ⟨B', -, hMr⟩ | ⟨Y, hx'', hY⟩
  · have hsuf : x'' <:+ P ++ x := by
      rw [hPx, hN, hMr]; exact ⟨L ++ u ++ E₂ ++ B', by simp only [List.append_assoc]⟩
    have := left_le10 T hM rfl hsuf ⟨b₁, hb₁, fz⟩
    simp only [List.length_append] at offl ⊢
    omega
  · subst hx''
    have fMr : FracPower b₁ (Mr ++ k₀ ++ y) := S47.frac_sub fz ⟨Y, [], by simp only [List.append_assoc, List.append_nil]⟩
    have hsuf : Mr <:+ P ++ x := by
      rw [hPx, hN]; exact ⟨L ++ u ++ E₂, by simp only [List.append_assoc]⟩
    have mle := left_le10 T hM rfl hsuf ⟨b₁, hb₁, fMr⟩
    have Nl : N₁.length = E₂.length + Mr.length := by rw [hN, List.length_append]
    have r63 := ret (x ++ k₀ ++ y) ⟨P, S, lq, pq⟩ b hb hfb
    simp only [List.length_append] at r63
    have mr63 : Mr.length + k₀.length + y.length < 53 * b.length := by omega
    have sE₃ : S47.Short (ctxR T) 10 E₃ :=
      FinWide.sideBit_short hC (by change 1 ≤ 10; decide) le_rfl
        (Or.inr ⟨E₃, ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩, List.infix_refl _⟩)
    have yb : Y.length < 21 * b.length := by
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
        have bsl : bs.length < 11 * b₁.length := by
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
            exact line_overlap10 hC rfl he hb₁ (S47.frac_sub fcb ⟨cs, [], by simp⟩) fbs hrot
        simp only [List.length_append]
        omega
    simp only [List.length_append]
    omega

theorem keep_after_core10 (hn : 377 ≤ n) {A Pre Y w G a P u S' : Wd m} {q : ℕ}
    (D : PatD (ctxR T) Y w G a) (H : (ctxR T).WordHyp 53 A) (frame : Pre++w <+: A)
    (og : (ctxR T).LongOcc 53 A P u S') (bf : P.length+u.length ≤ Pre.length)
    (succ : succOf P.length (TState.ofWord (ctxR T) 53 A).labels = some q)
    (after : Pre.length+w.length ≤ q) : Keep10 (ctxR T) A P.length q := by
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

theorem too_short10 (hn : 377 ≤ n) {A P u S' v : Wd m} {q K : ℕ}
    (og : (ctxR T).LongOcc 53 A P u S') (ov : OccAt (ctxR T) 53 A q v) (lt : P.length < q)
    (sh : S47.Short (ctxR T) 22 (seg A (P.length+u.length) K)) (hend : q+v.length ≤ K)
    (hK : K ≤ A.length) : False := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨f,hf,ff,big⟩ := ov.root
  rw [L718.seg_eq_win] at sh
  have := WindowPrefix.guard_entry_bound10 T ax ⟨P,S',og,rfl⟩ ov lt hf ff sh hend hK
  omega

end BurnsideOdd.TenRows.RowConstruction
