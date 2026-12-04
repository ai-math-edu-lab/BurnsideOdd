import BurnsideOdd.Lemma56
import BurnsideOdd.HatEnds

namespace BurnsideOdd

variable {α ι : Type*}

theorem TState.occ_run_ends [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {m : ι} {σ γ : List ι}
    (hσ : σ.Nodup) (hγ : γ.Nodup) (hmσ : m ∉ σ) (hmγ : m ∉ γ)
    {P x k y S b : List α} (h : s.Occ C m P x k y S b)
    {P₁ x₁ k₁ y₁ S₁ b₁ : List α} (h₁ : (s.run C σ).Occ C m P₁ x₁ k₁ y₁ S₁ b₁)
    {P₂ x₂ k₂ y₂ S₂ b₂ : List α} (h₂ : (s.run C γ).Occ C m P₂ x₂ k₂ y₂ S₂ b₂) :
    (((∃ p ∈ σ, succOf p s.labels = some m) ↔ (∃ p ∈ γ, succOf p s.labels = some m)) →
        x₁.length = x₂.length) ∧
      (((∃ p ∈ σ, succOf m s.labels = some p) ↔ (∃ p ∈ γ, succOf m s.labels = some p)) →
        y₁.length = y₂.length) := by
  obtain ⟨Pa, xa, ya, Sa, ba, ha, -, -, -, hxa, hya⟩ :=
    TState.occ_run hC hS1 hSle hτS hσ hmσ s hs h
  obtain ⟨Pc, xc, yc, Sc, bc, hc, -, -, -, hxc, hyc⟩ :=
    TState.occ_run hC hS1 hSle hτS hγ hmγ s hs h
  obtain ⟨-, hx₁, -, hy₁, -, -⟩ := TState.occ_unique hC ha h₁
  obtain ⟨-, hx₂, -, hy₂, -, -⟩ := TState.occ_unique hC hc h₂
  rw [← hx₁, ← hy₁, ← hx₂, ← hy₂]
  refine ⟨fun hL => ?_, fun hR => ?_⟩
  · by_cases hp : ∃ p ∈ σ, succOf p s.labels = some m
    · obtain ⟨p, hpσ, hpm⟩ := hp
      obtain ⟨p', hpγ, hpm'⟩ := hL.mp ⟨p, hpσ, hpm⟩
      have hpp : p' = p := succOf_inj s.labels hnd hpm' hpm
      rw [hpp] at hpγ
      have hpne : p ≠ m := succOf_ne s.labels hnd hpm
      have hs₁ := TState.invG_step hC hS1 hSle hτS p s hs
      have hm₁ : m ∈ (s.step C p).labels :=
        TState.mem_labels_step C (succOf_mem _ hpm) (Ne.symm hpne)
      obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, h₀⟩ := TState.occ_exists hs₁ hm₁
      have ea := TState.run_perm_of_invG hC hS1 hSle hτS (List.perm_cons_erase hpσ) hσ s hs
      have ec := TState.run_perm_of_invG hC hS1 hSle hτS (List.perm_cons_erase hpγ) hγ s hs
      have ea' : s.run C (p :: σ.erase p) = (s.step C p).run C (σ.erase p) := rfl
      have ec' : s.run C (p :: γ.erase p) = (s.step C p).run C (γ.erase p) := rfl
      rw [ea, ea'] at ha
      rw [ec, ec'] at hc
      have f1 := TState.frozen_left hC hS1 hSle hτS hs hnd hpm (hσ.erase p)
        (fun hm => hmσ (List.mem_of_mem_erase hm)) h₀ ha
      have f2 := TState.frozen_left hC hS1 hSle hτS hs hnd hpm (hγ.erase p)
        (fun hm => hmγ (List.mem_of_mem_erase hm)) h₀ hc
      rw [f1, f2]
    · have hp' : ¬ ∃ p ∈ γ, succOf p s.labels = some m := fun h' => hp (hL.mpr h')
      have e1 := hxa (fun ℓ hℓ he => hp ⟨ℓ, hℓ, succOf_of_predOf hnd he⟩)
      have e2 := hxc (fun ℓ hℓ he => hp' ⟨ℓ, hℓ, succOf_of_predOf hnd he⟩)
      rw [e1, e2]
  · by_cases hp : ∃ p ∈ σ, succOf m s.labels = some p
    · obtain ⟨p, hpσ, hsucc⟩ := hp
      obtain ⟨p', hpγ, hsucc'⟩ := hR.mp ⟨p, hpσ, hsucc⟩
      have hpp : p' = p := Option.some.inj (hsucc'.symm.trans hsucc)
      rw [hpp] at hpγ
      have hmp' : m ≠ p := succOf_ne s.labels hnd hsucc
      have hs₁ := TState.invG_step hC hS1 hSle hτS p s hs
      have hm₁ : m ∈ (s.step C p).labels :=
        TState.mem_labels_step C (succOf_mem_self _ hsucc) hmp'
      obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, h₀⟩ := TState.occ_exists hs₁ hm₁
      have ea := TState.run_perm_of_invG hC hS1 hSle hτS (List.perm_cons_erase hpσ) hσ s hs
      have ec := TState.run_perm_of_invG hC hS1 hSle hτS (List.perm_cons_erase hpγ) hγ s hs
      have ea' : s.run C (p :: σ.erase p) = (s.step C p).run C (σ.erase p) := rfl
      have ec' : s.run C (p :: γ.erase p) = (s.step C p).run C (γ.erase p) := rfl
      rw [ea, ea'] at ha
      rw [ec, ec'] at hc
      have f1 := TState.frozen_right hC hS1 hSle hτS hs hnd hsucc (hσ.erase p)
        (fun hm => hmσ (List.mem_of_mem_erase hm)) h₀ ha
      have f2 := TState.frozen_right hC hS1 hSle hτS hs hnd hsucc (hγ.erase p)
        (fun hm => hmγ (List.mem_of_mem_erase hm)) h₀ hc
      rw [f1, f2]
    · have hp' : ¬ ∃ p ∈ γ, succOf m s.labels = some p := fun h' => hp (hR.mpr h')
      have e1 := hya (fun ℓ hℓ he => hp ⟨ℓ, hℓ, he⟩)
      have e2 := hyc (fun ℓ hℓ he => hp' ⟨ℓ, hℓ, he⟩)
      rw [e1, e2]

theorem TState.side_root_len [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) {a : ι} {ρ : List ι} (hρ : ρ.Nodup)
    {P x k y S b : List α} (ho : s.Occ C a P x k y S b) {z : List α} {B : ℕ}
    (h : s.Side C ρ a z B) : B = b.length := by
  by_cases ha : a ∈ ρ
  · obtain ⟨_, _, _, _, _, _, hB, _, _⟩ := TState.side_hat_data hC hS1 hSle hτS hs hρ ha ho h
    exact hB
  · obtain ⟨_, _, _, _, _, _, _, hB⟩ := TState.side_occ_data hC hS1 hSle hτS hs hρ ha ho h
    exact hB

theorem TState.side_additive [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) (hBd : s.Bounded C) {p a q : ι}
    (hpa : succOf p s.labels = some a) (haq : succOf a s.labels = some q)
    {c₁ c₂ c₃ c₄ : List ι} (n₁ : c₁.Nodup) (n₂ : c₂.Nodup) (n₃ : c₃.Nodup) (n₄ : c₄.Nodup)
    (l₁ : ∀ m ∈ c₁, m ∈ s.labels) (l₂ : ∀ m ∈ c₂, m ∈ s.labels)
    (l₃ : ∀ m ∈ c₃, m ∈ s.labels) (l₄ : ∀ m ∈ c₄, m ∈ s.labels)
    (a12 : a ∈ c₁ ↔ a ∈ c₂) (aUpper : a ∈ c₁ ↔ a ∈ c₃) (aTop : a ∈ c₁ ↔ a ∈ c₄)
    (pUpper : p ∈ c₁ ↔ p ∈ c₃) (p24 : p ∈ c₂ ↔ p ∈ c₄)
    (q12 : q ∈ c₁ ↔ q ∈ c₂) (q34 : q ∈ c₃ ↔ q ∈ c₄)
    {z₁ z₂ z₃ z₄ : List α} {B₁ B₂ B₃ B₄ : ℕ}
    (h₁ : s.Side C c₁ a z₁ B₁) (h₂ : s.Side C c₂ a z₂ B₂)
    (h₃ : s.Side C c₃ a z₃ B₃) (h₄ : s.Side C c₄ a z₄ B₄) :
    z₁.length + z₄.length = z₂.length + z₃.length := by
  have hal : a ∈ s.labels := succOf_mem _ hpa
  obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists hs hal
  have hμ := hBd a hal P x k y S b ho
  have hN := TState.nbBound_of_bounded hBd a
  have hpne : p ≠ a := succOf_ne s.labels hnd hpa
  have hane : a ≠ q := succOf_ne s.labels hnd haq
  have hpq : p ≠ q := by
    intro e
    rw [e] at hpa
    exact succOf_asymm s.labels hnd hpa haq
  by_cases ha1 : a ∈ c₁
  ·
    have ha2 := a12.mp ha1
    have ha3 := aUpper.mp ha1
    have ha4 := aTop.mp ha1
    obtain ⟨w00, H00⟩ := TState.hatAt_exists hC hS1 hSle hτS hs hnd (ρ := []) List.nodup_nil (by simp) ho hμ
    obtain ⟨wMid, HMid⟩ := TState.hatAt_exists hC hS1 hSle hτS hs hnd (ρ := [p]) (by simp)
      (by simp [Ne.symm hpne]) ho hμ
    obtain ⟨w01, H01⟩ := TState.hatAt_exists hC hS1 hSle hτS hs hnd (ρ := [q]) (by simp)
      (by simp [hane]) ho hμ
    obtain ⟨w11, H11⟩ := TState.hatAt_exists hC hS1 hSle hτS hs hnd (ρ := [p, q]) (by simp [hpq])
      (by simp [Ne.symm hpne, hane]) ho hμ
    have hadd := TState.hatAt_additive hC hS1 hSle hτS hs hnd hpa haq ho hμ H00 HMid H01 H11
    obtain ⟨W, hW00, hWMid, hW01, hW11⟩ : ∃ W : Bool → Bool → ℕ,
        W false false = w00.length ∧ W true false = wMid.length ∧
        W false true = w01.length ∧ W true true = w11.length :=
      ⟨fun l r => if l then (if r then w11.length else wMid.length)
        else (if r then w01.length else w00.length), by simp, by simp, by simp, by simp⟩
    have hWc : ∀ (c : List ι) (z : List α) (B : ℕ), c.Nodup → (∀ m ∈ c, m ∈ s.labels) →
        a ∈ c → s.Side C c a z B → z.length = W (decide (p ∈ c)) (decide (q ∈ c)) := by
      intro c z B nd lc hac hside
      obtain ⟨Pa, xa, ka, ya, Sa, ba, Pa', Sa', hoa, hha, -⟩ := (TState.side_of_mem hac).mp hside
      have hat : s.HatAt C a (c.erase a) z := ⟨Pa, xa, ka, ya, Sa, ba, Pa', Sa', hoa, hha⟩
      have key : ∀ (ρ : List ι) (w : List α), ρ.Nodup → a ∉ ρ → (∀ m ∈ ρ, m ∈ s.labels) →
          (p ∈ ρ ↔ p ∈ c) → (q ∈ ρ ↔ q ∈ c) → s.HatAt C a ρ w → z = w := by
        intro ρ w ndρ haρ lρ hpρ hqρ hw
        exact TState.hatAt_congr hC hS1 hSle hτS hs hnd ndρ haρ lρ (nd.erase a) (not_mem_erase_self nd a)
          (fun m hm => lc m (List.mem_of_mem_erase hm))
          ((exists_pred_iff hnd hpa).trans
            (hpρ.trans ((exists_pred_iff hnd hpa).symm.trans (exists_erase_pred hnd).symm)))
          ((exists_succ_iff haq).trans
            (hqρ.trans ((exists_succ_iff haq).symm.trans (exists_erase_succ hnd).symm)))
          ho hμ hN hw hat
      have lp : p ∈ s.labels := succOf_mem_self _ hpa
      have lq : q ∈ s.labels := succOf_mem _ haq
      by_cases hp : p ∈ c <;> by_cases hq : q ∈ c
      · rw [decide_eq_true hp, decide_eq_true hq, hW11,
          key [p, q] w11 (by simp [hpq]) (by simp [Ne.symm hpne, hane])
            (fun m hm => by
              rcases List.mem_cons.mp hm with e | hm'
              · rw [e]; exact lp
              · rw [List.mem_singleton.mp hm']; exact lq)
            (by simp [hp]) (by simp [hq]) H11]
      · rw [decide_eq_true hp, decide_eq_false hq, hWMid,
          key [p] wMid (by simp) (by simp [Ne.symm hpne])
            (fun m hm => by rw [List.mem_singleton.mp hm]; exact lp)
            (by simp [hp]) (by simp [hq, Ne.symm hpq]) HMid]
      · rw [decide_eq_false hp, decide_eq_true hq, hW01,
          key [q] w01 (by simp) (by simp [hane])
            (fun m hm => by rw [List.mem_singleton.mp hm]; exact lq)
            (by simp [hp, hpq]) (by simp [hq]) H01]
      · rw [decide_eq_false hp, decide_eq_false hq, hW00,
          key [] w00 List.nodup_nil (by simp) (fun m hm => by simp at hm)
            (by simp [hp]) (by simp [hq]) H00]
    have e₁ := hWc c₁ z₁ B₁ n₁ l₁ ha1 h₁
    have e₂ := hWc c₂ z₂ B₂ n₂ l₂ ha2 h₂
    have e₃ := hWc c₃ z₃ B₃ n₃ l₃ ha3 h₃
    have e₄ := hWc c₄ z₄ B₄ n₄ l₄ ha4 h₄
    have d1 : decide (q ∈ c₂) = decide (q ∈ c₁) := decide_eq_decide.mpr q12.symm
    have d2 : decide (p ∈ c₃) = decide (p ∈ c₁) := decide_eq_decide.mpr pUpper.symm
    have d3 : decide (p ∈ c₄) = decide (p ∈ c₂) := decide_eq_decide.mpr p24.symm
    have d4 : decide (q ∈ c₄) = decide (q ∈ c₃) := decide_eq_decide.mpr q34.symm
    rw [d1] at e₂
    rw [d2] at e₃
    rw [d3, d4] at e₄
    have fin : ∀ l l' r r' : Bool, z₁.length = W l r → z₂.length = W l' r →
        z₃.length = W l r' → z₄.length = W l' r' →
        z₁.length + z₄.length = z₂.length + z₃.length := by
      intro l l' r r' f1 f2 f3 f4
      cases l <;> cases l' <;> cases r <;> cases r' <;>
        simp only [hW00, hWMid, hW01, hW11] at f1 f2 f3 f4 <;> omega
    exact fin _ _ _ _ e₁ e₂ e₃ e₄
  ·
    have ha2 : a ∉ c₂ := fun h => ha1 (a12.mpr h)
    have ha3 : a ∉ c₃ := fun h => ha1 (aUpper.mpr h)
    have ha4 : a ∉ c₄ := fun h => ha1 (aTop.mpr h)
    obtain ⟨P₁, x₁, y₁, S₁, b₁, ho₁, hz₁, -⟩ := TState.side_occ_data hC hS1 hSle hτS hs n₁ ha1 ho h₁
    obtain ⟨P₂, x₂, y₂, S₂, b₂, ho₂, hz₂, -⟩ := TState.side_occ_data hC hS1 hSle hτS hs n₂ ha2 ho h₂
    obtain ⟨P₃, x₃, y₃, S₃, b₃, ho₃, hz₃, -⟩ := TState.side_occ_data hC hS1 hSle hτS hs n₃ ha3 ho h₃
    obtain ⟨P₄, x₄, y₄, S₄, b₄, ho₄, hz₄, -⟩ := TState.side_occ_data hC hS1 hSle hτS hs n₄ ha4 ho h₄
    have hxUpper := (TState.occ_run_ends hC hS1 hSle hτS hs hnd n₁ n₃ ha1 ha3 ho ho₁ ho₃).1
      ((exists_pred_iff hnd hpa).trans (pUpper.trans (exists_pred_iff hnd hpa).symm))
    have hx24 := (TState.occ_run_ends hC hS1 hSle hτS hs hnd n₂ n₄ ha2 ha4 ho ho₂ ho₄).1
      ((exists_pred_iff hnd hpa).trans (p24.trans (exists_pred_iff hnd hpa).symm))
    have hy12 := (TState.occ_run_ends hC hS1 hSle hτS hs hnd n₁ n₂ ha1 ha2 ho ho₁ ho₂).2
      ((exists_succ_iff haq).trans (q12.trans (exists_succ_iff haq).symm))
    have hy34 := (TState.occ_run_ends hC hS1 hSle hτS hs hnd n₃ n₄ ha3 ha4 ho ho₃ ho₄).2
      ((exists_succ_iff haq).trans (q34.trans (exists_succ_iff haq).symm))
    rw [hz₁, hz₂, hz₃, hz₄]
    simp only [List.length_append]
    omega

end BurnsideOdd
