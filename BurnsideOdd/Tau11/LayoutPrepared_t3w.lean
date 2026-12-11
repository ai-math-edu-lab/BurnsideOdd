import BurnsideOdd.Tau11.LayoutRemnant
import BurnsideOdd.R557E

namespace BurnsideOdd.CLPREP.T3W

structure TurnT3W {m n τ δ : ℕ} {R : ℕ∞} (T : Tower m n τ δ R) (i : ℕ)
    (a u L Rr v L' D₁ D₃' E₃ Rt : Wd m) : Prop where
  hres : T.can i (L ++ v ++ Rr) = L' ++ D₃' ++ E₃ ++ Rt
  hL : L = L' ++ D₁
  hne : D₃' ≠ []
  triD : ∃ D₂ D₃ t, T.Tri i D₁ D₂ D₃ ∧ D₃ = D₃' ++ t
  triE : ∃ E₁ E₂, T.Tri i E₁ E₂ E₃
  tail : ∃ s, s <:+ u ∧ Rt <:+ s ++ Rr

end BurnsideOdd.CLPREP.T3W

namespace BurnsideOdd.CLPREP.T3W

open RankR Ind S47h

variable {m n k : ℕ}

private theorem suffix_of_literal {α : Type*} {C : RankCtx α}
    {P u S b v F ρ : List α} {N : ℕ}
    (root : b ∈ C.Root) (maximal : C.MaxOcc P u S)
    (line : u <+: (List.replicate N b).flatten)
    (excess : u = (List.replicate C.n b).flatten ++ v)
    (tail : ρ <:+ u) (literal : P ++ v = F ++ ρ) : ρ <:+ v := by
  have vu : v <:+ u := ⟨_, excess.symm⟩
  by_cases h : ρ.length ≤ v.length
  · exact List.suffix_of_suffix_length_le tail vu h
  obtain ⟨d, hd⟩ := List.suffix_of_suffix_length_le vu tail (by omega)
  have front : P = F ++ d := by
    rw [← hd, ← List.append_assoc] at literal
    exact List.append_cancel_right literal
  obtain ⟨u₀, hu₀⟩ := tail
  have pre : u₀ ++ d = (List.replicate C.n b).flatten := by
    rw [← hd, ← List.append_assoc, excess] at hu₀
    exact List.append_cancel_right hu₀
  have ext : d ++ u <:+ (List.replicate C.n b).flatten ++ u := by
    exact ⟨u₀, by rw [← List.append_assoc, pre]⟩
  have ray : (List.replicate C.n b).flatten ++ u <+: (List.replicate (C.n+N) b).flatten := by
    rw [List.replicate_add, List.flatten_append]
    exact (List.prefix_append_right_inj _).mpr line
  have empty := (maximal.2 d [] F S front (by simp)
    ⟨b, root, C.n + N, by simpa using ext.isInfix.trans ray.isInfix⟩).1
  rw [empty, List.nil_append] at hd
  rw [← hd]

theorem selected_type3 {T : TowerFull m n 11 0 (k : ℕ∞)} (hn : 413 ≤ n)
    {Y X P u S b v L₀ D₁ D₃' E₃ Rt ρ c : Wd m}
    (t : TurnG (ctxR T) Y X P u S b v)
    (big : 11 * b.length ≤ u.length)
    (three : TurnT3W (setData T (D0 T)).toTower k b u P S v L₀ D₁ D₃' E₃ Rt)
    (forward : Rt = ρ ++ S) (markRoot : c ∈ (ctxR T).Root)
    (mark : (List.replicate 11 c).flatten <:+: ρ) :
    u = (List.replicate n b).flatten ++ v ∧ X = P ++ v ++ S ∧
      ∃ v₀, v = v₀ ++ ρ ∧ D₃' ++ E₃ = D₁ ++ v₀ := by
  let T' := setData T (D0 T)
  obtain ⟨s, su, p, hp⟩ := three.tail
  have ps : p ++ ρ = s := by
    rw [forward, ← List.append_assoc] at hp
    exact List.append_cancel_right hp
  have tail : ρ <:+ u := (show ρ <:+ s from ⟨p, ps⟩).trans su
  have spelling : T'.can k (P ++ v ++ S) = (L₀ ++ D₃' ++ E₃) ++ ρ ++ S := by
    rw [three.hres, forward]
    simp only [List.append_assoc]
  have old : P ++ u ++ S ∈ T'.Can k := by
    have h := t.can
    rwa [t.hA] at h
  have maxL : ∀ (Q : Wd m) (z : Fin m × Bool),
      P = Q ++ [z] → ¬ FracPower b ([z] ++ u) := by
    intro Q z hQ hz
    exact List.cons_ne_nil _ _ (t.max.2 [z] [] Q S hQ (by simp)
      ⟨b,t.root, by simpa using hz⟩).1
  obtain ⟨N, line, complement⟩ :
      ∃ N, u <+: (List.replicate N b).flatten ∧ TurnCompl n b u v := by
    rcases t.compl with ⟨w, hw, hv⟩ | high
    · exact ⟨n, ⟨w,hw⟩, Or.inl (by
        rw [hv, ctxR_inv, TowerGlue.winv_linv, FreeGroup.invRev_invRev]
        exact hw)⟩
    · obtain ⟨N, line⟩ := high.prefix
      exact ⟨N,line,Or.inr high.1⟩
  obtain ⟨excess, literal⟩ := LayoutStages.marked_forward_remnant T' le_rfl
    (RankR.ih3 T (by omega)) (by decide) t.root markRoot old line big maxL complement spelling tail mark
  have Xlit : X = P ++ v ++ S := t.hB.trans literal
  have same : P ++ v = (L₀ ++ D₃' ++ E₃) ++ ρ :=
    List.append_cancel_right (literal.symm.trans spelling)
  obtain ⟨v₀, h⟩ := suffix_of_literal t.root t.max line excess tail same
  refine ⟨excess, Xlit, v₀, h.symm, ?_⟩
  rw [three.hL, ← h] at same
  simp only [List.append_assoc] at same
  have sides := List.append_cancel_left same
  simp only [← List.append_assoc] at sides
  exact (List.append_cancel_right sides).symm

theorem selected_fixed_cuts {T : TowerFull m n 11 0 (k : ℕ∞)} (hn : 413 ≤ n)
    {Y X P u S b v L₀ D₁ D₃' E₃ Rt ρ c : Wd m}
    (t : TurnG (ctxR T) Y X P u S b v)
    (big : 11 * b.length ≤ u.length)
    (three : TurnT3W (setData T (D0 T)).toTower k b u P S v L₀ D₁ D₃' E₃ Rt)
    (forward : Rt = ρ ++ S) (markRoot : c ∈ (ctxR T).Root)
    (mark : (List.replicate 11 c).flatten <:+: ρ) :
    D₃' ++ E₃ ++ ρ = D₁ ++ v ∧ S47.Short (ctxR T) 11 D₁ ∧ FracPower b v := by
  obtain ⟨excess, _, v₀, hv, sides⟩ := selected_type3 hn t big three forward markRoot mark
  obtain ⟨D₂,D₃,_,tri,_⟩ := three.triD
  have side : (ctxR T).Side D₁ := ⟨D₁,D₂,D₃,tri,Or.inl rfl⟩
  exact ⟨by rw [sides, hv, List.append_assoc],
    S47.side_short (RankR.hyps T (by omega) (by decide) (by omega)).1 side,
    S47.frac_sub (compl_fracPower t.compl) (show v <:+ u from ⟨_,excess.symm⟩).isInfix⟩

private theorem short_frac_no_three {α : Type*} {C : RankCtx α}
    {Y w G a D v b : List α} (ax : C.Axioms) (pat : Loc4.PatD C Y w G a)
    (short : S47.Short C C.τ D) (root : b ∈ C.Root) (fv : FracPower b v) :
    ¬ GapMid.Pat Y w 2 <:+: D ++ v := by
  rintro ⟨l,r,eq⟩
  have word : D ++ v = l ++ Y ++ Y ++ w ++ r := by
    simpa [GapMid.Pat, GapMid.pw, List.append_assoc] using eq.symm
  by_cases before : l.length + w.length ≤ D.length
  · have placed : D ++ v = l ++ w ++ (G ++ Y ++ w ++ r) := by
      calc
        _ = l ++ Y ++ Y ++ w ++ r := word
        _ = _ := by nth_rw 1 [pat.eq]; simp only [List.append_assoc]
    have inside : w <:+: D := GapMid.infix_of_pos (A := []) (C := v)
      (by simp) placed (by simp) (by simpa using before)
    have cost := short a pat.root _ (pat.pow.trans inside) ⟨C.τ, List.infix_refl _⟩
    rw [length_flatten_replicate] at cost
    exact Nat.lt_irrefl _ cost
  · have placed : D ++ v = (l ++ Y) ++ (Y ++ w) ++ r := by
      simpa only [List.append_assoc] using word
    have lengths := congrArg List.length placed
    have inside : Y ++ w <:+: v := GapMid.infix_of_pos (A := D) (C := [])
      (by simp) placed
      (by rw [List.length_append]; have := pat.w_le; omega)
      (by simp only [List.length_append] at lengths ⊢; omega)
    have fy : FracPower Y (Y ++ w) := by simpa [GapMid.Pat, GapMid.pw] using pat.frac 1
    have bound := S71b.frac_window_lt ax pat.prim pat.notRoot pat.root (k:=0)
      (by simpa using pat.powY) root fy (S47.frac_sub fv inside)
    have lower := pat.t_le
    rw [List.length_append] at bound
    omega

private theorem three_free_no_three {α : Type*} {Y w G D E ρ : List α}
    (lap : Y = w ++ G) (hD : ¬ w <:+: D) (hE : ¬ w <:+: E) (hρ : ¬ w <:+: ρ) :
    ¬ GapMid.Pat Y w 2 <:+: D ++ E ++ ρ := by
  rintro ⟨l,r,eq⟩
  have word : D ++ E ++ ρ = l ++ Y ++ Y ++ w ++ r := by
    simpa [GapMid.Pat, GapMid.pw, List.append_assoc] using eq.symm
  have first : D ++ E ++ ρ = l ++ w ++ (G ++ Y ++ w ++ r) := by
    calc
      _ = l ++ Y ++ Y ++ w ++ r := word
      _ = _ := by nth_rw 1 [lap]; simp only [List.append_assoc]
  have second : D ++ E ++ ρ = (l ++ Y) ++ w ++ (G ++ w ++ r) := by
    calc
      _ = l ++ Y ++ Y ++ w ++ r := word
      _ = _ := by nth_rw 2 [lap]; simp only [List.append_assoc]
  have size := congrArg List.length word
  have wy : w.length ≤ Y.length := by rw [lap, List.length_append]; omega
  have miss₁ : ¬ l.length + w.length ≤ D.length := by
    intro h
    exact hD (GapMid.infix_of_pos (A := []) (C := E ++ ρ)
      (by simp) first (by simp) (by simpa using h))
  have miss₂ : ¬ l.length + Y.length + w.length ≤ D.length + E.length := by
    intro h
    exact hE (GapMid.infix_of_pos rfl second (by rw [List.length_append]; omega)
      (by rwa [List.length_append]))
  exact hρ (GapMid.infix_of_pos (A := D ++ E) (C := []) (by simp) word
    (by simp only [List.length_append]; omega)
    (by simp only [List.length_append] at size ⊢; omega))

theorem space718_type3_cell {s : Final5.Stage3 m n 11 (k+1)} (hn : 413 ≤ n)
    {A B A' E B' V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    (pre : GapMid.Pre s.val (tieCR s.val) (s.val.dec (k+1))
      A B A' E B' V a₀ a₁ G kr mm 11 L R)
    {Y X P u S b v L₀ D₁ D₃' E₃ Rt ρ : Wd m}
    (t : TurnG (ctxR s.val) Y X P u S b v)
    (big : 11 * b.length ≤ u.length)
    (three : TurnT3W (setData s.val (D0 s.val)).toTower (k+1) b u P S v L₀ D₁ D₃' E₃ Rt)
    (forward : Rt = ρ ++ S) :
    ¬ GapMid.Pat (V.rotate kr) (RunCls.w0 a₀ a₁ mm) 2 <:+: D₃' ++ E₃ ++ ρ := by
  have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax pre.2.1 pre.2.2.1
  by_cases hit : GapMid.pw (a₀ ++ a₁) 11 <:+: ρ
  · obtain ⟨cut,short,frac⟩ := selected_fixed_cuts hn t big three forward pat.root hit
    rw [cut]
    exact short_frac_no_three ax pat short t.root frac
  · obtain ⟨D₂,D₃,t₀,triD,spell⟩ := three.triD
    obtain ⟨E₁,E₂,triE⟩ := three.triE
    have sd : (ctxR s.val).Side D₃ := ⟨D₁,D₂,D₃,triD,Or.inr (Or.inr rfl)⟩
    have se : (ctxR s.val).Side E₃ := ⟨E₁,E₂,E₃,triE,Or.inr (Or.inr rfl)⟩
    apply three_free_no_three pat.eq
    · intro hw
      exact GapMid.side_noPow s.val ax sd (show D₃' <+: D₃ from ⟨t₀,spell.symm⟩).isInfix
        pat.root (pat.pow.trans hw)
    · intro hw
      exact GapMid.side_noPow s.val ax se (List.infix_refl _) pat.root (pat.pow.trans hw)
    · exact fun hw => hit (pat.pow.trans hw)

end BurnsideOdd.CLPREP.T3W
