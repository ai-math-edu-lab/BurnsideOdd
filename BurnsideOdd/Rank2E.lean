import BurnsideOdd.Rank2D

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open Low RankR Ind

variable {m n τ : ℕ}

theorem push_length_le (n : ℕ) (c : Fin m × Bool) (L : Wd m) :
    (push n c L).length ≤ L.length + 1 := by
  cases L with
  | nil => simp [push]
  | cons d L' =>
    simp only [push]
    by_cases h1 : d = li c
    · rw [if_pos h1]; simp; omega
    · rw [if_neg h1]
      by_cases h2 : List.replicate (n / 2) c <+: d :: L'
      · rw [if_pos h2]
        have := h2.length_le
        simp only [List.length_append, List.length_replicate, List.length_drop,
          List.length_cons] at this ⊢
        omega
      · rw [if_neg h2]; simp

theorem can1_length_le (n : ℕ) : ∀ X : Wd m, (can1 n X).length ≤ X.length
  | [] => le_rfl
  | c :: X => by
    rw [can1_cons]
    have := push_length_le n c (can1 n X)
    have := can1_length_le n X
    simp only [List.length_cons]
    omega

theorem syl_last {L : Wd m} (hL : FreeGroup.IsReduced L) (hne : L ≠ []) :
    ∃ L₀ c e, L = L₀ ++ List.replicate e c ∧ 1 ≤ e ∧ ∀ z ∈ L₀.getLast?, z.1 ≠ c.1 := by
  obtain ⟨c, hc⟩ : ∃ c, L.getLast? = some c := by
    cases h : L.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
    | some c => exact ⟨c, rfl⟩
  obtain ⟨L₀, e, hL₀, hlast⟩ := exists_run_suffix c L
  have he : 1 ≤ e := by
    by_contra h0
    obtain rfl : e = 0 := by omega
    simp only [List.replicate_zero, List.append_nil] at hL₀
    rw [← hL₀] at hlast
    exact hlast hc
  refine ⟨L₀, c, e, hL₀, he, fun z hz e' => ?_⟩
  have hzc : z ≠ c := fun h => hlast (by rw [h] at hz; exact hz)
  have hred : FreeGroup.IsReduced (L₀.dropLast ++ z :: c :: List.replicate (e - 1) c) := by
    have e1 := (List.dropLast_append_getLast? z hz).symm
    rw [hL₀, show e = (e - 1) + 1 by omega, List.replicate_succ, e1] at hL
    simpa [List.append_assoc] using hL
  exact hzc (adj_eq hred e')

theorem syl_first {S : Wd m} (hS : FreeGroup.IsReduced S) (hne : S ≠ []) :
    ∃ d g S₀, S = List.replicate g d ++ S₀ ∧ 1 ≤ g ∧ ∀ z ∈ S₀.head?, z.1 ≠ d.1 := by
  obtain ⟨d, S', rfl⟩ : ∃ d S', S = d :: S' := by
    cases S with
    | nil => exact absurd rfl hne
    | cons d S' => exact ⟨d, S', rfl⟩
  obtain ⟨g, S₀, hS₀, hhead⟩ := exists_run_prefix d (d :: S')
  have hg : 1 ≤ g := by
    by_contra h0
    obtain rfl : g = 0 := by omega
    simp only [List.replicate_zero, List.nil_append] at hS₀
    rw [← hS₀] at hhead
    exact hhead rfl
  refine ⟨d, g, S₀, hS₀, hg, fun z hz e' => ?_⟩
  have hzd : z ≠ d := fun h => hhead (by rw [h] at hz; exact hz)
  obtain ⟨S₁, rfl⟩ : ∃ S₁, S₀ = z :: S₁ := by
    cases S₀ with
    | nil => simp at hz
    | cons z' S₁ => simp at hz; exact ⟨S₁, by rw [hz]⟩
  have hred : FreeGroup.IsReduced (List.replicate (g - 1) d ++ d :: z :: S₁) := by
    rw [hS₀, show g = (g - 1) + 1 by omega, List.replicate_succ'] at hS
    simpa [List.append_assoc] using hS
  exact hzd (adj_eq hred e'.symm).symm

section Ctx

variable (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

include hcan1 in
theorem can_ctxR1 (X : Wd m) : (ctxR T).can X = can1 n X := by
  rw [ctxR_can]; exact hcan1 X

include hcan1 in
theorem mem_Can_ctxR1 (hodd : n % 2 = 1) (hn3 : 3 ≤ n) {X : Wd m} :
    X ∈ (ctxR T).Can ↔ NF n X := by
  rw [ctxR_Can]
  constructor
  · intro h
    have := T.toTower.ih6 1 le_rfl X h
    rw [hcan1] at this
    rw [← this]
    exact nf_can1 hn3 hodd X
  · intro h
    have := T.toTower.can_mem 1 le_rfl X
    rw [hcan1, can1_nf hodd h] at this
    exact this

theorem relN_setData_one :
    relN (setData T (D0 T)).Rel 1 = relN T.Rel 1 := by
  unfold relN
  congr 2
  ext w
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hj, by rwa [setData_rel_of_le T _ hj] at h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hj, by rwa [setData_rel_of_le T _ hj]⟩

theorem cls_to_cl {A B : Wd m} (h : (ctxR T).cls A = (ctxR T).cls B) : cl T A = cl T B := by
  have h' : (QuotientGroup.mk (FreeGroup.mk A) :
      FreeGroup (Fin m) ⧸ relN (setData T (D0 T)).Rel 1) = QuotientGroup.mk (FreeGroup.mk B) := h
  rw [QuotientGroup.eq, relN_setData_one] at h'
  exact pi_eq_iff.mpr h'

theorem root2_data (hn : 1 ≤ n) {c : Wd m} (hc : c ∈ (ctxR T).Root) :
    FreeGroup.IsReduced (List.replicate n c).flatten ∧ 2 ≤ c.length := by
  have h1 := (mem_root T).1 hc
  have hl := Low.root_len_two T hn hc
  refine ⟨?_, hl⟩
  unfold relDef at h1
  simp only [one_ne_zero, ↓reduceIte] at h1
  obtain ⟨x, e, hcyc, -⟩ := h1
  have := S72c.cycRed_of_cycl T.toTower hcyc
  exact FreeGroup.IsReduced.infix this List.infix_append_left

variable {L u S a v : Wd m}

include hT in
theorem compl_nf (hodd : n % 2 = 1) (hτn : 2 * τ ≤ n) (hn : 1 ≤ n) (hτ2 : 2 ≤ τ)
    (ha : a ∈ (ctxR T).Root) (hv : (ctxR T).IsCompl a u v) : NF n v := by
  have hC0 : (ctxR T).Axioms := (hyps T hn (by omega) (by omega)).1
  have hb := hC0.root_inv a ha
  rw [ctxR_winv] at hb
  have hvb : v <+: (List.replicate n (FreeGroup.invRev a)).flatten := by
    have := hv.append_winv
    rw [ctxR_winv, ctxR_n, ctxR_winv] at this
    exact ⟨_, this⟩
  refine ⟨FreeGroup.IsReduced.infix (root2_data T hn hb).1 hvb.isInfix, fun c k hk => ?_⟩
  by_contra hcon
  have hfr : FracPower (FreeGroup.invRev a) (List.replicate k c) := ⟨n, hk.trans hvb.isInfix⟩
  apply root_no_letter T hn hb hfr c
  exact ⟨[], List.replicate (k - τ) c, by
    rw [List.nil_append, ← List.replicate_add]; congr 1; omega⟩

include hT in
theorem compl_break (hn : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : 2 * τ ≤ n) (ha : a ∈ (ctxR T).Root)
    (hv : (ctxR T).IsCompl a u v) (hvl : τ ≤ v.length) (hvr : FreeGroup.IsReduced v) :
    ∃ x y, [x, y] <:+: v ∧ x.1 ≠ y.1 := by
  have hC0 : (ctxR T).Axioms := (hyps T hn (by omega) (by omega)).1
  have hb := hC0.root_inv a ha
  rw [ctxR_winv] at hb
  have hvb : v <+: (List.replicate n (FreeGroup.invRev a)).flatten := by
    have := hv.append_winv
    rw [ctxR_winv, ctxR_n, ctxR_winv] at this
    exact ⟨_, this⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨c, v', rfl⟩ : ∃ c v', v = c :: v' := by
    cases v with
    | nil => simp at hvl; omega
    | cons c v' => exact ⟨c, v', rfl⟩
  have hall := all_eq_of_no_break hvr (fun x y hxy => hcon x y hxy)
  have hrep : c :: v' = List.replicate (c :: v').length c :=
    List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  apply root_no_letter T hn hb ⟨n, hvb.isInfix⟩ c
  rw [hrep]
  exact ⟨[], List.replicate ((c :: v').length - τ) c, by
    rw [List.nil_append, ← List.replicate_add]; congr 1; omega⟩

theorem compl_first (ha : a ∈ (ctxR T).Root) (hmax : (ctxR T).MaxOcc L u S)
    (hv : (ctxR T).IsCompl a u v) (hun : u.length < n * a.length) :
    ∀ p ∈ L.getLast?, ∀ q ∈ v.head?, q ≠ li p := by
  intro p hp q hq e
  obtain ⟨w, hw, rfl⟩ := hv
  rw [ctxR_n] at hw
  have hw0 : w ≠ [] := by
    rintro rfl
    have := congrArg List.length hw
    rw [List.append_nil, length_flatten_replicate] at this
    omega
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hun
    · exact h
  obtain ⟨wl, hwl⟩ : ∃ wl, w.getLast? = some wl := by
    cases h : w.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hw0
    | some z => exact ⟨z, rfl⟩
  have hq' : q = li wl := by
    rw [ctxR_winv] at hq
    simp only [FreeGroup.invRev, List.head?_reverse, List.getLast?_map, hwl] at hq
    simpa [li] using hq.symm
  have hpw : p = wl := by
    rw [hq'] at e
    have := congrArg li e
    rw [li_li, li_li] at this
    exact this.symm
  subst hpw
  obtain ⟨a', ha'⟩ : ∃ a', a = a' ++ [p] := by
    have hla : (List.replicate n a).flatten.getLast? = some p := by
      rw [← hw, List.getLast?_append, hwl]; rfl
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton] at hla
    have ha0 : a ≠ [] := by
      rintro rfl
      simp at hun
    rw [List.getLast?_append_of_ne_nil _ ha0] at hla
    obtain ⟨a', h⟩ := List.getLast?_eq_some_iff.mp hla
    exact ⟨a', h⟩
  obtain ⟨L₀, rfl⟩ : ∃ L₀, L = L₀ ++ [p] := by
    obtain ⟨L₀, h⟩ := List.getLast?_eq_some_iff.mp hp
    exact ⟨L₀, h⟩
  have hfr : (ctxR T).IsFrac ([p] ++ u ++ []) := by
    refine ⟨a, ha, n + 1, a', w, ?_⟩
    rw [List.replicate_succ, List.flatten_cons, ← hw, ha']
    simp [List.append_assoc]
  have := (hmax.2 [p] [] L₀ S rfl rfl hfr).1
  simp at this

theorem compl_last (ha : a ∈ (ctxR T).Root) (hmax : (ctxR T).MaxOcc L u S)
    (hv : (ctxR T).IsCompl a u v) (hun : u.length < n * a.length) :
    ∀ p ∈ v.getLast?, ∀ q ∈ S.head?, p ≠ li q := by
  intro p hp q hq e
  obtain ⟨w, hw, rfl⟩ := hv
  rw [ctxR_n] at hw
  obtain ⟨wf, w', rfl⟩ : ∃ wf w', w = wf :: w' := by
    cases w with
    | nil =>
      have := congrArg List.length hw
      rw [List.append_nil, length_flatten_replicate] at this
      omega
    | cons wf w' => exact ⟨wf, w', rfl⟩
  have hp' : p = li wf := by
    rw [ctxR_winv] at hp
    simp only [FreeGroup.invRev, List.getLast?_reverse, List.head?_map, List.head?_cons] at hp
    simpa [li] using hp.symm
  have hqw : q = wf := by
    rw [hp'] at e
    have := congrArg li e
    rw [li_li, li_li] at this
    exact this.symm
  subst hqw
  obtain ⟨S₀, rfl⟩ : ∃ S₀, S = q :: S₀ := by
    cases S with
    | nil => simp at hq
    | cons q' S₀ => simp at hq; exact ⟨S₀, by rw [hq]⟩
  have hfr : (ctxR T).IsFrac ([] ++ u ++ [q]) := by
    refine ⟨a, ha, n, [], w', ?_⟩
    rw [← hw]
    simp
  have := (hmax.2 [] [q] L S₀ (by simp) rfl hfr).2
  simp at this

include hT hcan1 in
theorem two_runs_len (hodd : n % 2 = 1) (hn3 : 3 ≤ n) {e f : ℕ} {c c₁ : Fin m × Bool}
    (he : 2 * e < n) (hf : 2 * f < n) (hcc : 1 ≤ e → 1 ≤ f → c ≠ li c₁) :
    e ≤ (can1 n (List.replicate e c ++ List.replicate f c₁)).length + f := by
  by_cases hm : e = 0 ∨ f = 0 ∨ c.1 ≠ c₁.1
  · have : can1 n (List.replicate e c ++ List.replicate f c₁) =
        List.replicate e c ++ List.replicate f c₁ := by
      apply can1_nf hodd
      rcases hm with rfl | rfl | h
      · simpa using nf_rep c₁ hf
      · simpa using nf_rep c he
      · exact nf_two_runs_ne he hf h
    rw [this, List.length_append, List.length_replicate, List.length_replicate]; omega
  · simp only [not_or, not_not] at hm
    obtain ⟨he0, hf0, hg⟩ := hm
    have hcc' : c = c₁ := by
      have h1 := hcc (by omega) (by omega)
      obtain ⟨c1, c2⟩ := c
      obtain ⟨d1, d2⟩ := c₁
      simp only at hg
      subst hg
      cases c2 <;> cases d2 <;> simp_all [li]
    subst hcc'
    rw [← List.replicate_add]
    by_cases h2 : 2 * (e + f) < n
    · rw [can1_nf hodd (nf_rep c h2), List.length_replicate]; omega
    · rw [can1_eq_of T hT hcan1 hodd hn3 (B := List.replicate (n - (e + f)) (li c))
        (nf_rep _ (by omega)) ?_]
      · simp; omega
      · have := flip_mem (N := N1 T) (n1_letter T hT) [] [] c (a := e + f) (b := n - (e + f))
          (by omega)
        simp only [List.nil_append, List.append_nil] at this
        exact pi_eq_iff.mpr this

include hT hcan1 in
theorem two_runs_len' (hodd : n % 2 = 1) (hn3 : 3 ≤ n) {h g : ℕ} {d₁ d : Fin m × Bool}
    (hh : 2 * h < n) (hg : 2 * g < n) (hcc : 1 ≤ h → 1 ≤ g → d₁ ≠ li d) :
    g ≤ (can1 n (List.replicate h d₁ ++ List.replicate g d)).length + h := by
  by_cases hm : h = 0 ∨ g = 0 ∨ d₁.1 ≠ d.1
  · have : can1 n (List.replicate h d₁ ++ List.replicate g d) =
        List.replicate h d₁ ++ List.replicate g d := by
      apply can1_nf hodd
      rcases hm with rfl | rfl | hne
      · simpa using nf_rep d hg
      · simpa using nf_rep d₁ hh
      · exact nf_two_runs_ne hh hg hne
    rw [this, List.length_append, List.length_replicate, List.length_replicate]; omega
  · simp only [not_or, not_not] at hm
    obtain ⟨hh0, hg0, hgen⟩ := hm
    have hcc' : d₁ = d := by
      have h1 := hcc (by omega) (by omega)
      obtain ⟨c1, c2⟩ := d₁
      obtain ⟨d1, d2⟩ := d
      simp only at hgen
      subst hgen
      cases c2 <;> cases d2 <;> simp_all [li]
    subst hcc'
    rw [← List.replicate_add]
    by_cases h2 : 2 * (h + g) < n
    · rw [can1_nf hodd (nf_rep d₁ h2), List.length_replicate]; omega
    · rw [can1_eq_of T hT hcan1 hodd hn3 (B := List.replicate (n - (h + g)) (li d₁))
        (nf_rep _ (by omega)) ?_]
      · simp; omega
      · have := flip_mem (N := N1 T) (n1_letter T hT) [] [] d₁ (a := h + g) (b := n - (h + g))
          (by omega)
        simp only [List.nil_append, List.append_nil] at this
        exact pi_eq_iff.mpr this

include hT hcan1 in
theorem turn_shape (hodd : n % 2 = 1) (hn3 : 3 ≤ n) (hτ2 : 2 ≤ τ) (hτn : 2 * τ ≤ n)
    (ha : a ∈ (ctxR T).Root) (hA : NF n (L ++ u ++ S)) (hmax : (ctxR T).MaxOcc L u S)
    (hv : (ctxR T).IsCompl a u v) (hun : u.length < n * a.length) (hvl : τ ≤ v.length) :
    ∃ (L₀ V S₀ : Wd m) (c c₁ d₁ d : Fin m × Bool) (e f h g : ℕ),
      L = L₀ ++ List.replicate e c ∧ v = List.replicate f c₁ ++ V ++ List.replicate h d₁ ∧
      S = List.replicate g d ++ S₀ ∧
      (L₀ = [] ∨ (1 ≤ e ∧ ∀ z ∈ L₀.getLast?, z.1 ≠ c.1)) ∧
      (S₀ = [] ∨ (1 ≤ g ∧ ∀ z ∈ S₀.head?, z.1 ≠ d.1)) ∧
      (L ≠ [] → 1 ≤ e) ∧ (S ≠ [] → 1 ≤ g) ∧
      1 ≤ f ∧ 1 ≤ h ∧ f < τ ∧ h < τ ∧ 2 * e < n ∧ 2 * g < n ∧
      e ≤ (can1 n (List.replicate e c ++ List.replicate f c₁)).length + f ∧
      g ≤ (can1 n (List.replicate h d₁ ++ List.replicate g d)).length + h ∧
      ∀ L₀' S₀' : Wd m, NF n (L₀' ++ List.replicate e c) →
        (L₀' = [] ∨ (1 ≤ e ∧ ∀ z ∈ L₀'.getLast?, z.1 ≠ c.1)) →
        NF n (List.replicate g d ++ S₀') →
        (S₀' = [] ∨ (1 ≤ g ∧ ∀ z ∈ S₀'.head?, z.1 ≠ d.1)) →
        (ctxR T).can (L₀' ++ List.replicate e c ++ v ++ (List.replicate g d ++ S₀')) =
          L₀' ++ can1 n (List.replicate e c ++ List.replicate f c₁) ++ V ++
            can1 n (List.replicate h d₁ ++ List.replicate g d) ++ S₀' := by
  have hn1 : 1 ≤ n := by omega
  have nL : NF n L := hA.infix (by rw [List.append_assoc]; exact List.infix_append_left)
  have nS : NF n S := hA.infix List.infix_append_right
  have nv : NF n v := compl_nf T hT hodd hτn hn1 hτ2 ha hv
  have hC0 : (ctxR T).Axioms := (hyps T hn1 (by omega) (by omega)).1
  have hb := hC0.root_inv a ha
  rw [ctxR_winv] at hb
  have hvb : v <+: (List.replicate n (FreeGroup.invRev a)).flatten := by
    have := hv.append_winv
    rw [ctxR_winv, ctxR_n, ctxR_winv] at this
    exact ⟨_, this⟩
  have hrun : ∀ k c, List.replicate k c <:+: v → k < τ := by
    intro k c hk
    by_contra hcon
    apply root_no_letter T hn1 hb ⟨n, hk.trans hvb.isInfix⟩ c
    exact ⟨[], List.replicate (k - τ) c, by
      rw [List.nil_append, ← List.replicate_add]; congr 1; omega⟩
  have hv0 : v ≠ [] := by intro h; rw [h] at hvl; simp at hvl; omega
  obtain ⟨c₁, f, v₁, hv₁, hf, hv₁h⟩ := syl_first nv.1 hv0
  have hv₁0 : v₁ ≠ [] := by
    rintro rfl
    obtain ⟨x, y, hxy, hne⟩ := compl_break T hT hn1 hτ2 hτn ha hv hvl nv.1
    rw [hv₁, List.append_nil] at hxy
    have hx : x = c₁ := eq_of_mem_rep (hxy.subset (by simp))
    have hy : y = c₁ := eq_of_mem_rep (hxy.subset (by simp))
    exact hne (by rw [hx, hy])
  obtain ⟨V, d₁, h, hV₁, hh, hVl⟩ := syl_last (nv.1.infix (by rw [hv₁]; exact List.infix_append_right)) hv₁0
  have hvform : v = List.replicate f c₁ ++ V ++ List.replicate h d₁ := by
    rw [hv₁, hV₁, List.append_assoc]
  have hVc : (V = [] ∧ c₁.1 ≠ d₁.1) ∨
      ((∀ a ∈ V.head?, a.1 ≠ c₁.1) ∧ (∀ a ∈ V.getLast?, a.1 ≠ d₁.1) ∧ V ≠ []) := by
    by_cases hV0 : V = []
    · left
      refine ⟨hV0, fun e' => ?_⟩
      rw [hV₁, hV0, List.nil_append] at hv₁h
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      exact hv₁h d₁ (by simp [List.replicate_succ]) e'.symm
    · right
      refine ⟨fun a ha' => ?_, hVl, hV0⟩
      apply hv₁h a
      rw [hV₁]
      cases V with
      | nil => exact absurd rfl hV0
      | cons x V' => simpa using ha'
  have hf' : f < τ := hrun f c₁ (by rw [hvform, List.append_assoc]; exact List.infix_append_left)
  have hh' : h < τ := hrun h d₁ (by rw [hvform]; exact List.infix_append_right)
  obtain ⟨L₀, c, e, hL, hP₀, hLe⟩ : ∃ L₀ c e, L = L₀ ++ List.replicate e c ∧
      (L₀ = [] ∨ (1 ≤ e ∧ ∀ z ∈ L₀.getLast?, z.1 ≠ c.1)) ∧ (L ≠ [] → 1 ≤ e) := by
    by_cases hL0 : L = []
    · exact ⟨[], c₁, 0, by simp [hL0], Or.inl rfl, fun h => absurd hL0 h⟩
    · obtain ⟨L₀, c, e, hL, he, hz⟩ := syl_last nL.1 hL0
      exact ⟨L₀, c, e, hL, Or.inr ⟨he, hz⟩, fun _ => he⟩
  obtain ⟨d, g, S₀, hS, hS₀, hSg⟩ : ∃ d g S₀, S = List.replicate g d ++ S₀ ∧
      (S₀ = [] ∨ (1 ≤ g ∧ ∀ z ∈ S₀.head?, z.1 ≠ d.1)) ∧ (S ≠ [] → 1 ≤ g) := by
    by_cases hS0 : S = []
    · exact ⟨d₁, 0, [], by simp [hS0], Or.inl rfl, fun h => absurd hS0 h⟩
    · obtain ⟨d, g, S₀, hS, hg, hz⟩ := syl_first nS.1 hS0
      exact ⟨d, g, S₀, hS, Or.inr ⟨hg, hz⟩, fun _ => hg⟩
  have he' : 2 * e < n := nL.2 c e (by rw [hL]; exact List.infix_append_right)
  have hg' : 2 * g < n := nS.2 d g (by rw [hS]; exact List.infix_append_left)
  have hvh : v.head? = some c₁ := by
    rw [hvform]
    obtain ⟨f₀, rfl⟩ : ∃ f₀, f = f₀ + 1 := ⟨f - 1, by omega⟩
    simp [List.replicate_succ]
  have hvl' : v.getLast? = some d₁ := by
    rw [hvform]
    obtain ⟨h₀, rfl⟩ : ∃ h₀, h = h₀ + 1 := ⟨h - 1, by omega⟩
    rw [List.replicate_succ', ← List.append_assoc, List.getLast?_append]
    simp
  have hc : 1 ≤ e → c ≠ li c₁ := by
    intro he1 e'
    have hLl : L.getLast? = some c := by
      obtain ⟨e₀, rfl⟩ : ∃ e₀, e = e₀ + 1 := ⟨e - 1, by omega⟩
      rw [hL, List.replicate_succ', ← List.append_assoc, List.getLast?_append]
      simp
    apply compl_first T ha hmax hv hun c hLl c₁ hvh
    rw [e', li_li]
  have hd : 1 ≤ g → d₁ ≠ li d := by
    intro hg1 e'
    have hSh : S.head? = some d := by
      obtain ⟨g₀, rfl⟩ : ∃ g₀, g = g₀ + 1 := ⟨g - 1, by omega⟩
      rw [hS]
      simp [List.replicate_succ]
    exact compl_last T ha hmax hv hun d₁ hvl' d hSh e'
  refine ⟨L₀, V, S₀, c, c₁, d₁, d, e, f, h, g, hL, hvform, hS, hP₀, hS₀, hLe, hSg, hf, hh, hf',
    hh', he', hg', two_runs_len T hT hcan1 hodd hn3 he' (by omega) (fun he1 _ => hc he1),
    two_runs_len' T hT hcan1 hodd hn3 (by omega) hg' (fun _ hg1 => hd hg1), ?_⟩
  intro L₀' S₀' hnL' hL₀' hnS' hS₀'
  rw [can_ctxR1 T hcan1]
  have := turn_explicit T hT hcan1 hodd hn3 (P₀ := L₀') (V := V) (S₀ := S₀') (c := c) (c₁ := c₁)
    (d₁ := d₁) (d := d) (e := e) (f := f) (h := h) (g := g) hnL'
    (by rw [← hvform]; exact nv) hnS' hf hh hL₀' hS₀' hVc hc hd
  rw [← hvform] at this
  exact this

end Ctx

end Rank2

end BurnsideOdd
