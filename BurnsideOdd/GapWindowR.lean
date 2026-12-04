import BurnsideOdd.GapWindow
import BurnsideOdd.RankR

namespace BurnsideOdd

namespace S47f

open RankCtx S47 S47h S47i

variable {α : Type*} {C : RankCtx α}

def PathG (C : RankCtx α) (P : ℚ → Prop) (S : Set (List α)) : List α → List α → Prop :=
  Relation.ReflTransGen (fun A B => A ∈ S ∧ B ∈ S ∧ ∃ q, P q ∧ TurnGR C A B q)

theorem pathG_of_pathM {P : ℚ → Prop} {S : Set (List α)} {A B : List α}
    (h : PathM C P S A B) : PathG C P S A B := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨h1, h2, q, hq, L, u, R, a, v, T, hne, hqe⟩ := hst
    exact Relation.ReflTransGen.tail ih ⟨h1, h2, q, hq, TurnGR.of_data T hne hqe⟩

theorem hat_inverseG {ι : Type*} [DecidableEq ι] (hC : C.Axioms) (hSτ : C.S ≤ C.τ)
    {l : List ι} {s : TState ι α} (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can)
    (hl : s.labels = l) {σ : List ι} (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) {j : ι}
    (hj : j ∈ σ) {P' w S' : List α} (h : Stb.HatIn C s σ j P' w S') {c' ŵ : List α}
    (hc' : c' ∈ C.Root) (hŵ : C.IsCompl c' w ŵ ∨ ComplHigh C c' w ŵ) :
    C.can (P' ++ ŵ ++ S') = (s.run C (σ.erase j)).word := by
  obtain ⟨l', hs', hA', -, hjl'⟩ := Stb.before_last hC hSτ hs hA hl hσ hsub hj
  obtain ⟨P, x, k, y, S, b, hocc, hhat⟩ := h
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hL, hR, hw, hM⟩ := hhat
  subst hw
  obtain ⟨hMo, hb, hfb, hkb⟩ := occAux_data _ _ _ hocc
  obtain ⟨-, h2⟩ := hs'.2 j hjl' _ _ _ _ _ _ hocc
  have hword := TState.occ_word hocc
  have hA'' : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by rw [← hword]; exact hA'
  have hal : a.length = b.length := hC.root_length_eq hb ha (fracPower_core hfb)
    (fracPower_core (IsCompl.fracPower hv)) hkb
  have hcost := hC.cost_remainder ha hv T
  have hlen := hv.length
  rw [hal] at hcost hlen
  have hv' : (C.τ + 1) * a.length ≤ v'.length := by
    rw [hal]
    have e : (4 * C.τ + 1 + Stb.closeCount C l' (s.run C (σ.erase j)) j * (2 * C.τ + 1)) *
        b.length = (4 * C.τ + 1) * b.length +
          Stb.closeCount C l' (s.run C (σ.erase j)) j * (2 * C.τ + 1) * b.length := by ring
    have e2 : (4 * C.τ + 1) * b.length = (C.τ + 1) * b.length + 3 * (C.τ * b.length) := by ring
    have e3 := Nat.mul_le_mul_right b.length hSτ
    omega
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  obtain ⟨M, s₀, hs₀⟩ := compl_prefix hŵ
  have hfc'w : FracPower c' (x₁ ++ v' ++ w₁) := ⟨M, ⟨[], s₀, by simpa using hs₀⟩⟩
  have hfc'v' : FracPower c' v' := frac_sub hfc'w ⟨x₁, w₁, rfl⟩
  have hc'l : c'.length = a.length := by
    rw [hC.root_length_eq hc₀ hc' hfv' hfc'v' (by rw [hc₀l]; exact hv'), hc₀l]
  have hfrx : C.IsFrac (x₁ ++ v') := isFrac_infix hM.1 ⟨[], w₁, by simp⟩
  obtain ⟨t₀, ht₀⟩ := hC.prolong_left ha hv T hv' hfrx
  have hm := (hC.root_primitive _ hc₀).length_pos
  have hpre : t₀ ++ (x₁ ++ v') <+:
      (List.replicate (x₁.length + C.n) (winv C.inv a)).flatten := by
    refine ⟨E₁ ++ winv C.inv (x ++ k ++ y), ?_⟩
    have e : t₀ ++ (x₁ ++ v') ++ (E₁ ++ winv C.inv (x ++ k ++ y)) =
        (t₀ ++ x₁) ++ (v' ++ E₁ ++ winv C.inv (x ++ k ++ y)) := by
      simp [List.append_assoc]
    rw [e, ht₀, flatten_replicate_add, ← hv.append_winv, T.hv]
    simp [List.append_assoc]
  obtain ⟨r, hr⟩ := prefix_rotate hm hpre
  have hroot : c' = (winv C.inv a).rotate t₀.length :=
    prefix_root_eq (p := x₁ ++ v') (r := r) (r' := w₁ ++ s₀) hr
      (by rw [← hs₀]; simp [List.append_assoc])
      (by rw [List.length_rotate, hc'l, hc₀l])
      (by
        rw [List.length_rotate, hc₀l, List.length_append]
        have : a.length ≤ (C.τ + 1) * a.length := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega)
  have hcls := cls_complG hC hŵ
  rw [hroot] at hcls
  have hinv : C.cls (P' ++ ŵ ++ S') = C.cls (P ++ (x ++ k ++ y) ++ S) := by
    refine cls_inverse hC ha hv T.hv (Lhs := L' ++ D₃) (Rhs := E₃ ++ R') ?_ ?_ hL hR ht₀ hcls
    · rw [hC.cls_append, T.hL, hC.cls_append, ← hC.tri_cls _ _ _ T.triD]
      group
    · rw [hC.cls_append, T.hR, hC.cls_append, ← hC.tri_cls _ _ _ T.triE]
      group
  rw [hC.can_eq_of_cls _ _ hinv, hC.can_of_mem _ hA'', hword]

theorem cor_conf_G (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {A : List α}
    {s : TState ℕ α} (hs : FullState C A s) (hsA : A ∈ C.Can)
    (hnew : NoNew C s.labels s (9 * (C.τ : ℚ) + 5)) {B : List α}
    (hp : PathG C (fun q => 9 * (C.τ : ℚ) + 5 ≤ q) Set.univ A B) :
    ∃ σ : List ℕ, σ.Nodup ∧ (∀ i ∈ σ, i ∈ s.labels) ∧ (s.run C σ).word = B := by
  have hsA' : s.word ∈ C.Can := by rw [hs.word]; exact hsA
  induction hp with
  | refl => exact ⟨[], List.nodup_nil, (by intro i hi; cases hi), hs.word⟩
  | tail _ hst ih =>
    obtain ⟨σ, hσ, hsub, hW⟩ := ih
    obtain ⟨-, -, q, hq, L, u, R, a, v, T, hne, hqe⟩ := hst
    have hal := (hC.root_primitive a T.root).length_pos
    have hlen : (9 * (C.τ : ℚ) + 5) * a.length ≤ u.length := by
      rw [hqe, le_div_iff₀ (by exact_mod_cast hal)] at hq
      exact hq
    have hX : (s.run C σ).word = L ++ u ++ R := by rw [hW]; exact T.hA
    have hfa : FracPower a u := by
      obtain ⟨N, hN⟩ := compl_prefix T.compl
      exact ⟨N, hN.isInfix⟩
    rcases hnew σ hσ hsub L u R a hX T.max T.root hfa hlen with
      ⟨j, hj, hh⟩ | ⟨m, hm, hmσ, x, k, y, b, hocc, hu⟩
    · refine ⟨σ.erase j, hσ.erase j, fun i hi => hsub i (List.mem_of_mem_erase hi), ?_⟩
      rw [T.hB]
      exact (hat_inverseG hC hSτ hs.stable hsA' rfl hσ hsub hj hh T.root T.compl).symm
    · refine ⟨σ ++ [m], nodup_concat hσ hmσ, ?_, ?_⟩
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact hsub i hi
        · rw [List.mem_singleton.mp hi]; exact hm
      · obtain ⟨l', hs', hA', hl', hin⟩ := Stb.stable_run hC hSτ σ s.labels s hs.stable hsA'
          rfl hσ hsub
        have hsol' : Stb.SolA C l' [] (s.run C σ).head (s.run C σ).tail :=
          hs'.1.2 [] List.nodup_nil (by intro i hi; cases hi)
        have hv : C.IsCompl a (x ++ k ++ y) v := by
          rcases T.compl with hv | hhigh
          · exact hu ▸ hv
          · exfalso
            obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ hocc
            obtain ⟨h1, h2⟩ := hs'.2 m (hin m hm hmσ) _ _ _ _ _ _ hocc
            have hab : a.length = b.length :=
              hC.root_length_eq hb T.root hfb (hu ▸ hfa) h1
            have hhl := hhigh.length
            rw [hu, hab] at hhl
            have hbl := (hC.root_primitive b hb).length_pos
            have hpos : b.length ≤ (4 * C.τ + 1 +
                Stb.closeCount C l' (s.run C σ) m * (2 * C.τ + 1)) * b.length :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
        rw [Stb.run_concat, Stb.step_word_occ hC hsol' hA' (hin m hm hmσ) hocc T.root hv, T.hB]

theorem reach_finite_G (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSτ : C.S ≤ C.τ)
    (hτS : C.τ ≤ 2 * C.S + 2) (A : List α) :
    {B | A ∈ S47.SCan C (mu C) ∧ LongBound C A ∧
      PathG C (fun q => 9 * (C.τ : ℚ) + 5 ≤ q) Set.univ A B}.Finite := by
  by_cases hA : A ∈ S47.SCan C (mu C) ∧ LongBound C A
  · obtain ⟨s, hs⟩ := exists_full hC hS1 hSτ hτS hA.1
    have hnew := noNew_full hC hS1 hSτ hτS hA.1 hA.2 hs
    have hfin := (Finset.finite_toSet s.labels.toFinset.powerset).image
      (fun T : Finset ℕ => (s.run C (s.labels.filter (fun i => decide (i ∈ T)))).word)
    refine hfin.subset ?_
    rintro B ⟨-, -, hp⟩
    obtain ⟨σ, hσ, hsub, hW⟩ := cor_conf_G hC hSτ hs hA.1.1 hnew hp
    refine ⟨σ.toFinset, ?_, ?_⟩
    · simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
      intro i hi
      rw [List.mem_toFinset] at hi ⊢
      exact hsub i hi
    · have hnd : (s.labels.filter (fun i => decide (i ∈ σ.toFinset))).Nodup :=
        hs.stable.1.1.filter _
      have hp' : (s.labels.filter (fun i => decide (i ∈ σ.toFinset))).Perm σ :=
        perm_of_mem hnd hσ (fun x => by
          rw [List.mem_filter, decide_eq_true_eq, List.mem_toFinset]
          exact ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩)
      show (s.run C _).word = B
      rw [run_perm hC hs.stable.1 hnd (fun i hi => (List.mem_filter.mp hi).1) hp', hW]
  · refine Set.finite_empty.subset ?_
    rintro B ⟨h1, h2, -⟩
    exact absurd ⟨h1, h2⟩ hA

theorem lemma_4_75_G (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSτ : C.S ≤ C.τ)
    (hτS : C.τ ≤ 2 * C.S + 2) {κ : ℚ}
    (hθ : 9 * (C.τ : ℚ) + 5 ≤ κ + S47.eps C) (hKn : κ + S47.eps C ≤ C.n)
    {A A₁ A₂ : List α} (hA : A ∈ S47.SCan C (mu C)) (hbd : LongBound C A)
    (h₁ : A₁ ∈ S47.SCan C κ) (h₂ : A₂ ∈ S47.SCan C κ)
    (p₁ : PathG C (fun q => 9 * (C.τ : ℚ) + 5 ≤ q) Set.univ A A₁)
    (p₂ : PathG C (fun q => 9 * (C.τ : ℚ) + 5 ≤ q) Set.univ A A₂) :
    PathG C (fun q => (C.τ : ℚ) + 1 ≤ q) (S47.SCan C (κ + S47.eps C)) A₂ A₁ := by
  obtain ⟨s, hs⟩ := exists_full hC hS1 hSτ hτS hA
  have hsA : s.word ∈ C.Can := by rw [hs.word]; exact hA.1
  have hnew := noNew_full hC hS1 hSτ hτS hA hbd hs
  obtain ⟨σ₁, hσ₁, hsub₁, hW₁⟩ := cor_conf_G hC hSτ hs hA.1 hnew p₁
  obtain ⟨σ₂, hσ₂, hsub₂, hW₂⟩ := cor_conf_G hC hSτ hs hA.1 hnew p₂
  have hτκ : (C.τ : ℚ) + 1 ≤ κ + S47.eps C := by
    have : (0 : ℚ) ≤ C.τ := by positivity
    linarith
  have h := lemma_4_75_conf hC hSτ hs.stable hsA rfl hnew
    (hatLocal_full hC hS1 hSτ hτS hA hbd hs) hθ hτκ hKn hσ₁ hσ₂ hsub₁ hsub₂
    (by rw [hW₁]; exact h₁.2) (by rw [hW₂]; exact h₂.2)
  rw [hW₁, hW₂] at h
  exact pathG_of_pathM h

end S47f

namespace RankR

variable {m n τ k : ℕ}

section Open2Fields

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

theorem scan_mu_ctx6 {A : Wd m} (hA : A ∈ S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5))) :
    A ∈ S47.SCan (ctxR T) (S47f.mu (ctxR T)) ∧ S47f.LongBound (ctxR T) A := by
  constructor
  · refine S47.scan_mono ?_ hA
    unfold S47f.mu
    rw [ctxR_n, ctxR_τ]
    linarith
  · apply S47f.longBound_of_scan
    refine S47.scan_mono (le_of_eq ?_) hA
    rw [ctxR_n, ctxR_S, ctxR_τ]
    ring

theorem open2_stab_finite (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) :
    ∀ A, ((ctx6 T tieW).stab A).Finite := by
  intro A
  obtain ⟨hC, -, hSτ⟩ := hyps T hn1 hτ hτn
  have hS1 : 1 ≤ (ctxR T).S := by rw [ctxR_S]; omega
  have hτS : (ctxR T).τ ≤ 2 * (ctxR T).S + 2 := by rw [ctxR_S, ctxR_τ]; omega
  refine (S47f.reach_finite_G hC hS1 hSτ hτS A).subset ?_
  rintro B ⟨hA, hp⟩
  obtain ⟨h1, h2⟩ := scan_mu_ctx6 T hA
  exact ⟨h1, h2, hp⟩

theorem open2_lemXp (hτ : 2 ≤ τ) (hn : 12 * τ + 4 ≤ n) :
    ∀ A A₁ A₂, A ∈ (ctx6 T tieW).SCan (ctx6 T tieW).mu →
      A₁ ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kap → A₂ ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kap →
      (ctx6 T tieW).PathBase A A₁ → (ctx6 T tieW).PathBase A A₂ →
      (ctx6 T tieW).Path (fun q => ((ctx6 T tieW).τ : ℚ) + 1 ≤ q)
        ((ctx6 T tieW).SCan (ctx6 T tieW).kapE) A₂ A₁ := by
  intro A A₁ A₂ hA h₁ h₂ p₁ p₂
  obtain ⟨hC, -, hSτ⟩ := hyps T (by omega) hτ (by omega)
  have hS1 : 1 ≤ (ctxR T).S := by rw [ctxR_S]; omega
  have hτS : (ctxR T).τ ≤ 2 * (ctxR T).S + 2 := by rw [ctxR_S, ctxR_τ]; omega
  obtain ⟨hA', hbd⟩ := scan_mu_ctx6 T hA
  have hkap : (ctx6 T tieW).kap = (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + τ := rfl
  have heps : S47.eps (ctxR T) = 2 * (τ : ℚ) + 1 := rfl
  have hkapE : (ctx6 T tieW).kapE = (ctx6 T tieW).kap + S47.eps (ctxR T) := rfl
  have hn' : (12 * (τ : ℚ) + 4) ≤ n := by exact_mod_cast hn
  have hτ' : (2 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hθ : 9 * ((ctxR T).τ : ℚ) + 5 ≤ (ctx6 T tieW).kap + S47.eps (ctxR T) := by
    rw [hkap, heps, ctxR_τ]
    linarith
  have hKn : (ctx6 T tieW).kap + S47.eps (ctxR T) ≤ (ctxR T).n := by
    rw [hkap, heps, ctxR_n]
    linarith
  have h := S47f.lemma_4_75_G hC hS1 hSτ hτS hθ hKn hA' hbd h₁ h₂ p₁ p₂
  rw [hkapE]
  exact h

end Open2Fields

end RankR

end BurnsideOdd
