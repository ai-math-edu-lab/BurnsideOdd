import BurnsideOdd.HatCount

namespace BurnsideOdd

variable {α ι : Type*}

theorem lt_of_getElem? {l : List ι} {p : ℕ} {a : ι} (h : l[p]? = some a) : p < l.length := by
  by_contra hcon
  have hnone : l[p]? = none := List.getElem?_eq_none (by omega)
  rw [hnone] at h
  exact absurd h (by simp)

theorem getElem?_succ_of_succOf [DecidableEq ι] {a m : ι} :
    ∀ (l : List ι) (q : ℕ), l.Nodup → l[q]? = some a → succOf a l = some m →
      l[q + 1]? = some m := by
  intro l
  induction l with
  | nil =>
    intro q _ h
    simp at h
  | cons c l ih =>
    intro q hnd h hs
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    cases q with
    | zero =>
      have hca : c = a := by simpa using h
      rw [hca, succOf_cons_self] at hs
      cases l with
      | nil => simp at hs
      | cons e l =>
        have he : e = m := by simpa using hs
        simp [he]
    | succ q =>
      have h1 : l[q]? = some a := by simpa using h
      have hca : c ≠ a := by
        intro e
        apply hc
        rw [e]
        exact List.mem_of_getElem? h1
      rw [succOf_cons_ne hca] at hs
      have h2 := ih q hl h1 hs
      simpa using h2

theorem rightOf_of_getElem? {a a' : ι} :
    ∀ (l : List ι) (q : ℕ), l[q]? = some a → l[q + 1]? = some a' → RightOf l a a' := by
  intro l
  induction l with
  | nil =>
    intro q h _
    simp at h
  | cons c l ih =>
    intro q h h'
    cases q with
    | zero =>
      have hca : c = a := by simpa using h
      cases l with
      | nil => simp at h'
      | cons e l =>
        have he : e = a' := by simpa using h'
        exact ⟨[], [], l, by simp [hca, he]⟩
    | succ q =>
      have h1 : l[q]? = some a := by simpa using h
      have h2 : l[q + 1]? = some a' := by simpa using h'
      obtain ⟨l₁, l₂, l₃, e⟩ := ih q h1 h2
      exact ⟨c :: l₁, l₂, l₃, by simp [e]⟩

theorem shared_getElem? {l seq seq' : List ι} {d : ℕ}
    (hd : ∀ p a, seq[p]? = some a → l[d + p]? = some a)
    (hd' : ∀ p a, seq'[p]? = some a → l[d + p]? = some a) {p : ℕ} {a : ι}
    (hp : p < seq'.length) (ha : seq[p]? = some a) : seq'[p]? = some a := by
  have hc : seq'[p]? = some (seq'[p]'hp) := List.getElem?_eq_getElem hp
  have e1 := hd p a ha
  have e2 := hd' p _ hc
  rw [e1] at e2
  rw [hc, ← Option.some.inj e2]

theorem mem_toggle_self [DecidableEq ι] {j : ι} {σ : List ι} (h : σ.Nodup) :
    j ∈ toggle j σ ↔ j ∉ σ := by
  by_cases hj : j ∈ σ
  · have e : toggle j σ = σ.erase j := by simp [toggle, hj]
    rw [e]
    exact ⟨fun hm => absurd hm (not_mem_erase_self h j), fun hn => absurd hj hn⟩
  · have e : toggle j σ = j :: σ := by simp [toggle, hj]
    rw [e]
    exact ⟨fun _ => hj, fun _ => by simp⟩

theorem mem_of_mem_toggle [DecidableEq ι] {a j : ι} {σ : List ι} (h : a ∈ toggle j σ) :
    a = j ∨ a ∈ σ := by
  by_cases hj : j ∈ σ
  · have e : toggle j σ = σ.erase j := by simp [toggle, hj]
    rw [e] at h
    exact Or.inr (List.mem_of_mem_erase h)
  · have e : toggle j σ = j :: σ := by simp [toggle, hj]
    rw [e] at h
    exact List.mem_cons.mp h

theorem mem_cons_iff_of_ne {a b : ι} {l : List ι} (h : a ≠ b) : a ∈ b :: l ↔ a ∈ l :=
  ⟨fun hm => (List.mem_cons.mp hm).resolve_left h, fun hm => List.mem_cons_of_mem _ hm⟩

theorem exists_pred_iff [DecidableEq ι] {l σ : List ι} (hnd : l.Nodup) {p a : ι}
    (hpa : succOf p l = some a) : (∃ m ∈ σ, succOf m l = some a) ↔ p ∈ σ := by
  constructor
  · rintro ⟨m, hm, hsm⟩
    have e : m = p := succOf_inj l hnd hsm hpa
    rw [← e]
    exact hm
  · intro h
    exact ⟨p, h, hpa⟩

theorem exists_succ_iff [DecidableEq ι] {l σ : List ι} {a q : ι}
    (haq : succOf a l = some q) : (∃ m ∈ σ, succOf a l = some m) ↔ q ∈ σ := by
  constructor
  · rintro ⟨m, hm, hsm⟩
    have e : m = q := Option.some.inj (hsm.symm.trans haq)
    rw [← e]
    exact hm
  · intro h
    exact ⟨q, h, haq⟩

theorem exists_erase_pred [DecidableEq ι] {l σ : List ι} (hnd : l.Nodup) {a : ι} :
    (∃ m ∈ σ.erase a, succOf m l = some a) ↔ (∃ m ∈ σ, succOf m l = some a) := by
  constructor
  · rintro ⟨m, hm, hsm⟩
    exact ⟨m, List.mem_of_mem_erase hm, hsm⟩
  · rintro ⟨m, hm, hsm⟩
    exact ⟨m, (List.mem_erase_of_ne (succOf_ne l hnd hsm)).mpr hm, hsm⟩

theorem exists_erase_succ [DecidableEq ι] {l σ : List ι} (hnd : l.Nodup) {a : ι} :
    (∃ m ∈ σ.erase a, succOf a l = some m) ↔ (∃ m ∈ σ, succOf a l = some m) := by
  constructor
  · rintro ⟨m, hm, hsm⟩
    exact ⟨m, List.mem_of_mem_erase hm, hsm⟩
  · rintro ⟨m, hm, hsm⟩
    exact ⟨m, (List.mem_erase_of_ne (succOf_ne l hnd hsm).symm).mpr hm, hsm⟩

theorem TState.occ_run_congr [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {m : ι} {σ γ : List ι}
    (hσ : σ.Nodup) (hγ : γ.Nodup) (hmσ : m ∉ σ) (hmγ : m ∉ γ)
    (hL : (∃ p ∈ σ, succOf p s.labels = some m) ↔ (∃ p ∈ γ, succOf p s.labels = some m))
    (hR : (∃ p ∈ σ, succOf m s.labels = some p) ↔ (∃ p ∈ γ, succOf m s.labels = some p))
    {P x k y S b : List α} (h : s.Occ C m P x k y S b)
    {P₁ x₁ k₁ y₁ S₁ b₁ : List α} (h₁ : (s.run C σ).Occ C m P₁ x₁ k₁ y₁ S₁ b₁)
    {P₂ x₂ k₂ y₂ S₂ b₂ : List α} (h₂ : (s.run C γ).Occ C m P₂ x₂ k₂ y₂ S₂ b₂) :
    k₁ = k ∧ k₂ = k ∧ x₁.length = x₂.length ∧ y₁.length = y₂.length := by
  obtain ⟨Pa, xa, ya, Sa, ba, ha, -, -, -, hxa, hya⟩ :=
    TState.occ_run hC hS1 hSle hτS hσ hmσ s hs h
  obtain ⟨Pc, xc, yc, Sc, bc, hc, -, -, -, hxc, hyc⟩ :=
    TState.occ_run hC hS1 hSle hτS hγ hmγ s hs h
  obtain ⟨-, hx₁, hk₁, hy₁, -, -⟩ := TState.occ_unique hC ha h₁
  obtain ⟨-, hx₂, hk₂, hy₂, -, -⟩ := TState.occ_unique hC hc h₂
  rw [← hx₁, ← hy₁, ← hx₂, ← hy₂]
  refine ⟨hk₁.symm, hk₂.symm, ?_, ?_⟩
  ·
    by_cases hp : ∃ p ∈ σ, succOf p s.labels = some m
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
  ·
    by_cases hp : ∃ p ∈ σ, succOf m s.labels = some p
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

theorem TState.side_congr [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {a : ι} {σ γ : List ι}
    (hσ : σ.Nodup) (hγ : γ.Nodup) (hσl : ∀ m ∈ σ, m ∈ s.labels) (hγl : ∀ m ∈ γ, m ∈ s.labels)
    (ha : a ∈ σ ↔ a ∈ γ)
    (hL : (∃ m ∈ σ, succOf m s.labels = some a) ↔ (∃ m ∈ γ, succOf m s.labels = some a))
    (hR : (∃ m ∈ σ, succOf a s.labels = some m) ↔ (∃ m ∈ γ, succOf a s.labels = some m))
    {P x k y S b : List α} (ho : s.Occ C a P x k y S b)
    (hμ : (x ++ k ++ y).length + (4 * C.S + 3 * C.τ + 3) * b.length ≤ C.n * b.length)
    (hN : s.NbBound C a) {z₁ z₂ : List α} {B₁ B₂ : ℕ}
    (h₁ : s.Side C σ a z₁ B₁) (h₂ : s.Side C γ a z₂ B₂) :
    B₁ = B₂ ∧ z₁.length = z₂.length := by
  by_cases haσ : a ∈ σ
  · have haγ : a ∈ γ := ha.mp haσ
    obtain ⟨_, _, _, _, _, _, hB₁, _, _⟩ := TState.side_hat_data hC hS1 hSle hτS hs hσ haσ ho h₁
    obtain ⟨_, _, _, _, _, _, hB₂, _, _⟩ := TState.side_hat_data hC hS1 hSle hτS hs hγ haγ ho h₂
    obtain ⟨Pa, xa, ka, ya, Sa, ba, Pa', Sa', hoa, hha, -⟩ := (TState.side_of_mem haσ).mp h₁
    obtain ⟨Pc, xc, kc, yc, Sc, bc, Pc', Sc', hoc, hhc, -⟩ := (TState.side_of_mem haγ).mp h₂
    have hL' : (∃ m ∈ σ.erase a, succOf m s.labels = some a) ↔
        (∃ m ∈ γ.erase a, succOf m s.labels = some a) :=
      (exists_erase_pred hnd).trans (hL.trans (exists_erase_pred hnd).symm)
    have hR' : (∃ m ∈ σ.erase a, succOf a s.labels = some m) ↔
        (∃ m ∈ γ.erase a, succOf a s.labels = some m) :=
      (exists_erase_succ hnd).trans (hR.trans (exists_erase_succ hnd).symm)
    have e : z₂ = z₁ := TState.hatAt_congr hC hS1 hSle hτS hs hnd (hσ.erase a)
      (not_mem_erase_self hσ a) (fun m hm => hσl m (List.mem_of_mem_erase hm)) (hγ.erase a)
      (not_mem_erase_self hγ a) (fun m hm => hγl m (List.mem_of_mem_erase hm)) hL' hR' ho hμ hN
      ⟨Pa, xa, ka, ya, Sa, ba, Pa', Sa', hoa, hha⟩ ⟨Pc, xc, kc, yc, Sc, bc, Pc', Sc', hoc, hhc⟩
    exact ⟨hB₁.trans hB₂.symm, by rw [e]⟩
  · have haγ : a ∉ γ := fun h => haσ (ha.mpr h)
    obtain ⟨P₁, x₁, y₁, S₁, b₁, ho₁, hz₁, hB₁⟩ := TState.side_occ_data hC hS1 hSle hτS hs hσ haσ ho h₁
    obtain ⟨P₂, x₂, y₂, S₂, b₂, ho₂, hz₂, hB₂⟩ := TState.side_occ_data hC hS1 hSle hτS hs hγ haγ ho h₂
    obtain ⟨-, -, hx, hy⟩ := TState.occ_run_congr hC hS1 hSle hτS hs hnd hσ hγ haσ haγ hL hR ho ho₁ ho₂
    refine ⟨hB₁.trans hB₂.symm, ?_⟩
    rw [hz₁, hz₂]
    simp only [List.length_append]
    omega

def TState.Bounded [DecidableEq ι] (C : RankCtx α) (s : TState ι α) : Prop :=
  ∀ a ∈ s.labels, ∀ P x k y S b, s.Occ C a P x k y S b →
    (x ++ k ++ y).length + (4 * C.S + 3 * C.τ + 3) * b.length ≤ C.n * b.length

theorem TState.nbBound_of_bounded [DecidableEq ι] {C : RankCtx α} {s : TState ι α}
    (hBd : s.Bounded C) (i : ι) : s.NbBound C i where
  nbL := fun m Pm xm km ym Sm bm hm ho => hBd m (succOf_mem_self _ hm) Pm xm km ym Sm bm ho
  nbR := fun m Pm xm km ym Sm bm hm ho => hBd m (succOf_mem _ hm) Pm xm km ym Sm bm ho

theorem TState.side_congr' [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) (hBd : s.Bounded C) {p a : ι}
    (hpa : succOf p s.labels = some a) {σ γ : List ι} (hσ : σ.Nodup) (hγ : γ.Nodup)
    (hσl : ∀ m ∈ σ, m ∈ s.labels) (hγl : ∀ m ∈ γ, m ∈ s.labels)
    (hp : p ∈ σ ↔ p ∈ γ) (ha : a ∈ σ ↔ a ∈ γ)
    (hR : (∃ m ∈ σ, succOf a s.labels = some m) ↔ (∃ m ∈ γ, succOf a s.labels = some m))
    {z₁ z₂ : List α} {B₁ B₂ : ℕ} (h₁ : s.Side C σ a z₁ B₁) (h₂ : s.Side C γ a z₂ B₂) :
    B₁ = B₂ ∧ z₁.length = z₂.length := by
  have hal : a ∈ s.labels := succOf_mem _ hpa
  obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists hs hal
  exact TState.side_congr hC hS1 hSle hτS hs hnd hσ hγ hσl hγl ha
    ((exists_pred_iff hnd hpa).trans (hp.trans (exists_pred_iff hnd hpa).symm)) hR ho
    (hBd a hal P x k y S b ho) (TState.nbBound_of_bounded hBd a) h₁ h₂

def Cmp : Bool → ℕ → ℕ → Prop
  | true, zz, lb => zz ≤ lb
  | false, zz, lb => lb < zz

theorem cmp_true {a b : ℕ} : Cmp true a b ↔ a ≤ b := Iff.rfl

theorem cmp_false {a b : ℕ} : Cmp false a b ↔ b < a := Iff.rfl

structure TState.Cand [DecidableEq ι] (C : RankCtx α) (s : TState ι α) (lam m : ℕ → ℕ)
    (kind : Bool) (seq σ : List ι) : Prop where
  common : s.CertCommon C lam m seq σ
  c2 : ∀ p a, 1 ≤ p → p + 1 < seq.length → seq[p]? = some a →
    ∃ z B, s.Side C σ a z B ∧ 2 * z.length ≤ lam (m p) * B
  last : ∀ a, seq.getLast? = some a →
    ∃ z B, s.Side C σ a z B ∧ Cmp kind (2 * z.length) (lam (m (seq.length - 1)) * B)
  c5 : ∀ a ℓ, seq.getLast? = some a → RightOf s.labels a ℓ →
    ∃ z B, s.Side C (ℓ :: σ) a z B ∧ Cmp kind (2 * z.length) (lam (m (seq.length - 1)) * B)

end BurnsideOdd
