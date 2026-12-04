import BurnsideOdd.Lemma56Left

namespace BurnsideOdd

variable {α ι : Type*}

def LeastOf (p : ℕ → Prop) (N : ℕ) : Prop := p N ∧ ∀ k, p k → N ≤ k

theorem exists_leastOf {p : ℕ → Prop} (h : ∃ n, p n) : ∃ N, LeastOf p N := by
  by_contra hcon
  have key : ∀ N n, n < N → ¬ p n := by
    intro N
    induction N with
    | zero =>
      intro n hn
      omega
    | succ N ih =>
      intro n hn hp
      apply hcon
      refine ⟨n, hp, fun k hk => ?_⟩
      by_contra hlt
      exact ih k (by omega) hk
  obtain ⟨n, hn⟩ := h
  exact key (n + 1) n (by omega) hn

theorem LeastOf.unique {p : ℕ → Prop} {N N' : ℕ} (h : LeastOf p N) (h' : LeastOf p N') :
    N = N' := by
  have h1 := h.2 N' h'.1
  have h2 := h'.2 N h.1
  omega

theorem rightOf_ne [DecidableEq ι] {l : List ι} (hnd : l.Nodup) {a q ℓ : ι}
    (hs : succOf a l = some q) (hr : RightOf l q ℓ) : ℓ ≠ a ∧ ℓ ≠ q ∧ ℓ ∈ l := by
  have ha : a ∈ l := succOf_mem_self _ hs
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  have hi1 := getElem?_succ_of_succOf l i hnd hi hs
  obtain ⟨j, hj, hjl⟩ := rightOf_index hnd hi1 hr
  refine ⟨?_, ?_, List.mem_of_getElem? hjl⟩
  · intro e
    rw [e] at hjl
    have e' := nodup_getElem?_inj l _ _ hnd hjl hi
    omega
  · intro e
    rw [e] at hjl
    have e' := nodup_getElem?_inj l _ _ hnd hjl hi1
    omega

structure SideSys.Quant [DecidableEq ι] (Y : SideSys ι α) (n E K : ℕ) : Prop where
  two : ∀ {a : ι}, a ∈ Y.labels → ∀ {σ γ : List ι}, σ.Nodup → γ.Nodup →
    (∀ c ∈ σ, c ∈ Y.labels) → (∀ c ∈ γ, c ∈ Y.labels) → (a ∈ σ ↔ a ∈ γ) →
    ∀ {z₁ z₂ : List α} {B₁ B₂ : ℕ}, Y.Side σ a z₁ B₁ → Y.Side γ a z₂ B₂ →
      z₁.length < z₂.length + 2 * (E * B₁)
  compl : ∀ {a : ι}, a ∈ Y.labels → ∀ {ρ : List ι}, ρ.Nodup → (∀ c ∈ ρ, c ∈ Y.labels) →
    a ∈ ρ → ∀ {z u : List α} {B B' : ℕ}, Y.Side ρ a z B → Y.Side (ρ.erase a) a u B' →
      n * B < u.length + z.length + K * B ∧
        u.length + z.length < n * B + K * B

theorem SideSys.mem_rev_of_mem {Y : SideSys ι α} {c : ι} (h : c ∈ Y.labels) :
    c ∈ Y.rev.labels := by
  show c ∈ Y.labels.reverse
  exact List.mem_reverse.mpr h

theorem SideSys.Quant.rev [DecidableEq ι] {Y : SideSys ι α} {n E K : ℕ} (hQ : Y.Quant n E K) :
    Y.rev.Quant n E K where
  two := by
    intro a hal σ γ nσ nγ lσ lγ ha z₁ z₂ B₁ B₂ h₁ h₂
    exact hQ.two (SideSys.mem_of_mem_rev hal) nσ nγ
      (fun c hc => SideSys.mem_of_mem_rev (lσ c hc))
      (fun c hc => SideSys.mem_of_mem_rev (lγ c hc)) ha h₁ h₂
  compl := by
    intro a hal ρ nρ lρ haρ z u B B' hz hu
    exact hQ.compl (SideSys.mem_of_mem_rev hal) nρ
      (fun c hc => SideSys.mem_of_mem_rev (lρ c hc)) haρ hz hu

theorem SideSys.rev_rev (Y : SideSys ι α) : Y.rev.rev = Y := by
  cases Y
  simp [SideSys.rev]

theorem SideSys.long_side [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {a : ι} (hal : a ∈ Y.labels) {L : ℕ} (hL : n + K + 4 * E ≤ L)
    {γ : List ι} (nγ : γ.Nodup) (lγ : ∀ c ∈ γ, c ∈ Y.labels) {z : List α} {B : ℕ}
    (hz : Y.Side γ a z B) (hlong : L * B < 2 * z.length)
    {c c' : List ι} (nc : c.Nodup) (nc' : c'.Nodup) (lc : ∀ x ∈ c, x ∈ Y.labels)
    (lc' : ∀ x ∈ c', x ∈ Y.labels) (hc : a ∈ c ↔ a ∈ γ) (hc' : ¬ (a ∈ c' ↔ a ∈ γ))
    {w w' : List α} {Bw Bw' : ℕ} (hw : Y.Side c a w Bw) (hw' : Y.Side c' a w' Bw') :
    w'.length < w.length := by
  obtain ⟨β, hβ, hroot⟩ := SideSys.root_len_exists hY hal
  have eB := hroot γ z B nγ hz
  have eBw' := hroot c' w' Bw' nc' hw'
  rw [eB] at hlong
  have hl : n * β + K * β + 4 * (E * β) ≤ L * β := by
    have h := Nat.mul_le_mul_right β hL
    have e1 : (n + K + 4 * E) * β = n * β + K * β + 4 * (E * β) := by ring
    rw [e1] at h
    exact h
  have t1 := hQ.two hal nγ nc lγ lc hc.symm hz hw
  rw [eB] at t1
  by_cases haγ : a ∈ γ
  ·
    have hac' : a ∉ c' := fun h => hc' ⟨fun _ => haγ, fun _ => h⟩
    have n1 : (a :: c').Nodup := List.nodup_cons.mpr ⟨hac', nc'⟩
    have l1 : ∀ x ∈ a :: c', x ∈ Y.labels := fun x hx =>
      (List.mem_cons.mp hx).elim (fun e => by rw [e]; exact hal) (lc' x)
    obtain ⟨v, Bv, hv⟩ := hY.exists_side hal n1
    have eBv := hroot (a :: c') v Bv n1 hv
    have t2 := hQ.two hal nγ n1 lγ l1 ⟨fun _ => by simp, fun _ => haγ⟩ hz hv
    rw [eB] at t2
    have hw'' : Y.Side ((a :: c').erase a) a w' Bw' := by
      simpa using hw'
    obtain ⟨-, cp⟩ := hQ.compl hal n1 l1 (by simp) hv hw''
    rw [eBv] at cp
    omega
  ·
    have hac' : a ∈ c' := by
      by_contra h
      exact hc' ⟨fun h' => absurd h' h, fun h' => absurd h' haγ⟩
    have n1 : (c'.erase a).Nodup := nc'.erase a
    have l1 : ∀ x ∈ c'.erase a, x ∈ Y.labels := fun x hx => lc' x (List.mem_of_mem_erase hx)
    obtain ⟨u, Bu, hu⟩ := hY.exists_side hal n1
    have t2 := hQ.two hal nγ n1 lγ l1
      ⟨fun h => absurd h haγ, fun h => absurd h (not_mem_erase_self nc' a)⟩ hz hu
    rw [eB] at t2
    obtain ⟨-, cp⟩ := hQ.compl hal nc' lc' hac' hw' hu
    rw [eBw'] at cp
    omega

def SideSys.HasSeq [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (kind : Bool)
    (a q : ι) (f : Bool) : Prop :=
  ∃ seq σ, Y.Cand lam m kind seq σ ∧ seq[0]? = some a ∧ seq[1]? = some q ∧
    (q ∈ σ ↔ f = true)

def SideSys.CertR [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (a q : ι) (f : Bool) :
    Prop :=
  Y.HasSeq lam m true a q f

def SideSys.UncertR [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (a q : ι) (f : Bool) :
    Prop :=
  Y.HasSeq lam m false a q f

theorem SideSys.certR_or_uncertR [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    (lam m : ℕ → ℕ) {a q : ι} (hs01 : succOf a Y.labels = some q) (hc1 : Y.EssNonIso a q)
    (f : Bool) : Y.CertR lam m a q f ∨ Y.UncertR lam m a q f := by
  obtain ⟨seq, σ, kind, hcand, h0, h1, hf⟩ := SideSys.exists_cand hY lam m hs01 hc1 f
  cases kind with
  | true => exact Or.inl ⟨seq, σ, hcand, h0, h1, hf⟩
  | false => exact Or.inr ⟨seq, σ, hcand, h0, h1, hf⟩

theorem SideSys.not_certR_and_uncertR [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {lam m : ℕ → ℕ} {a q : ι} {f : Bool} (h : Y.CertR lam m a q f)
    (h' : Y.UncertR lam m a q f) : False := by
  obtain ⟨seq, σ, hcand, h0, h1, hf⟩ := h
  obtain ⟨seq', σ', hcand', h0', -, hf'⟩ := h'
  have r := (SideSys.Cand.unique_full hY hcand hcand' h0 h0' h1 (hf.trans hf'.symm)).2.2
  cases r

theorem SideSys.cert_one [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1)) {a q : ι}
    (hs01 : succOf a Y.labels = some q) (hc1 : Y.EssNonIso a q) :
    Y.CertR lam m a q false ∨ Y.CertR lam m a q true := by
  have hnd := hY.nodup
  have hal : a ∈ Y.labels := succOf_mem_self _ hs01
  have hql : q ∈ Y.labels := succOf_mem _ hs01
  obtain ⟨β, hβ, hroot⟩ := SideSys.root_len_exists hY hql
  have nq : [q].Nodup := by simp
  have lq : ∀ c ∈ [q], c ∈ Y.labels := fun c hc => by
    rw [List.mem_singleton.mp hc]
    exact hql
  obtain ⟨u0, Bu, hu0⟩ := hY.exists_side hql (γ := []) List.nodup_nil
  obtain ⟨v0, Bv, hv0⟩ := hY.exists_side hql nq
  have eBu := hroot [] u0 Bu List.nodup_nil hu0
  have eBv := hroot [q] v0 Bv nq hv0
  have hu0' : Y.Side ([q].erase q) q u0 Bu := by
    simpa using hu0
  obtain ⟨-, hc2⟩ := hQ.compl hql nq lq (by simp) hv0 hu0'
  rw [eBv] at hc2
  rw [eBu] at hu0
  rw [eBv] at hv0
  have hl : n * β + K * β + 4 * (E * β) ≤ lam (m 1) * β := by
    have h := Nat.mul_le_mul_right β hlam
    have e1 : (n + K + 4 * E) * β = n * β + K * β + 4 * (E * β) := by ring
    rw [e1] at h
    exact h
  have build : ∀ (f : Bool) (w0 : List α) (ρ0 : List ι), ρ0.Nodup →
      (∀ c ∈ ρ0, c ∈ Y.labels) → (q ∈ ρ0 ↔ f = true) → Y.Side ρ0 q w0 β →
      2 * w0.length < n * β + K * β → Y.CertR lam m a q f := by
    intro f w0 ρ0 nρ0 lρ0 hq0 hw0 hsmall
    obtain ⟨σ, hP, hf⟩ := SideSys.pre_init hY lam m hs01 hc1 f
    have nσ := hP.common.nodup
    have subσ : ∀ c ∈ σ, c = a ∨ c = q := fun c hc => by
      have h := hP.common.sub c hc
      simpa using h
    have lσ : ∀ c ∈ σ, c ∈ Y.labels := fun c hc =>
      (subσ c hc).elim (fun e => by rw [e]; exact hal) (fun e => by rw [e]; exact hql)
    have bound : ∀ (γ : List ι) (z : List α) (B : ℕ), γ.Nodup → (∀ c ∈ γ, c ∈ Y.labels) →
        (q ∈ γ ↔ f = true) → Y.Side γ q z B → Cmp true (2 * z.length) (lam (m 1) * B) := by
      intro γ z B nγ lγ hqγ hz
      have eB := hroot γ z B nγ hz
      have h2 := hQ.two hql nγ nρ0 lγ lρ0 (hqγ.trans hq0.symm) hz hw0
      rw [eB] at h2
      rw [eB]
      apply cmp_true.mpr
      omega
    obtain ⟨zM, BM, hM⟩ := hY.exists_side hql nσ
    have h5 : ∀ ℓ, RightOf Y.labels q ℓ →
        ∃ z B, Y.Side (ℓ :: σ) q z B ∧ Cmp true (2 * z.length) (lam (m 1) * B) := by
      intro ℓ hr
      obtain ⟨hℓa, hℓq, hℓl⟩ := rightOf_ne hnd hs01 hr
      have hℓσ : ℓ ∉ σ := fun hm => (subσ ℓ hm).elim hℓa hℓq
      have nℓ : (ℓ :: σ).Nodup := List.nodup_cons.mpr ⟨hℓσ, nσ⟩
      have lℓ : ∀ c ∈ ℓ :: σ, c ∈ Y.labels := fun c hc =>
        (List.mem_cons.mp hc).elim (fun e => by rw [e]; exact hℓl) (lσ c)
      obtain ⟨z, B, hz⟩ := hY.exists_side hql nℓ
      exact ⟨z, B, hz,
        bound (ℓ :: σ) z B nℓ lℓ ((mem_cons_iff_of_ne (Ne.symm hℓq)).trans hf) hz⟩
    have hlen : [a, q].length = 1 + 1 := rfl
    have hc : [a, q][1]? = some q := by simp
    exact ⟨[a, q], σ,
      hP.cand_of_last hlen hc true hM (bound σ zM BM nσ lσ hf hM) h5, by simp, by simp, hf⟩
  rcases Nat.lt_or_ge (2 * u0.length) (n * β + K * β) with hsm | hbig
  · exact Or.inl (build false u0 [] List.nodup_nil (by simp) (by simp) hu0 hsm)
  · exact Or.inr (build true v0 [q] nq lq (by simp) hv0 (by omega))

def SideSys.AdmSide [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (a : ι) (γ : List ι) :
    Prop :=
  ∀ q, succOf a Y.labels = some q →
    (q ∈ γ → Y.EssNonIso a q ∧ Y.CertR lam m a q true) ∧
    (q ∉ γ → Y.EssNonIso a q → Y.CertR lam m a q false)

def SideSys.Adm [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (a : ι) (γ : List ι) :
    Prop :=
  γ.Nodup ∧ (∀ c ∈ γ, c ∈ Y.labels) ∧ a ∉ γ ∧ Y.AdmSide lam m a γ ∧ Y.rev.AdmSide lam m a γ

theorem SideSys.adm_rev [DecidableEq ι] {Y : SideSys ι α} {lam m : ℕ → ℕ} {a : ι}
    {γ : List ι} : Y.rev.Adm lam m a γ ↔ Y.Adm lam m a γ := by
  unfold SideSys.Adm
  rw [SideSys.rev_rev]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, fun c hc => SideSys.mem_of_mem_rev (h2 c hc), h3, h5, h4⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, fun c hc => SideSys.mem_rev_of_mem (h2 c hc), h3, h5, h4⟩

theorem SideSys.adm_choice [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1)) (a : ι) :
    ∃ R : List ι, R.Nodup ∧ (∀ c ∈ R, succOf a Y.labels = some c) ∧
      ∀ γ : List ι, (∀ q, succOf a Y.labels = some q → (q ∈ γ ↔ q ∈ R)) →
        Y.AdmSide lam m a γ := by
  by_cases h : ∃ q, succOf a Y.labels = some q
  · obtain ⟨q, hq⟩ := h
    have none_case : ∀ (hc : Y.EssNonIso a q → Y.CertR lam m a q false),
        ∃ R : List ι, R.Nodup ∧ (∀ c ∈ R, succOf a Y.labels = some c) ∧
          ∀ γ : List ι, (∀ q, succOf a Y.labels = some q → (q ∈ γ ↔ q ∈ R)) →
            Y.AdmSide lam m a γ := by
      intro hc
      refine ⟨[], List.nodup_nil, by simp, ?_⟩
      intro γ hγ q' hq'
      have e : q' = q := Option.some.inj (hq'.symm.trans hq)
      rw [e]
      have hqγ : q ∉ γ := fun hm => by
        have h1 := (hγ q hq).mp hm
        simp at h1
      exact ⟨fun hm => absurd hm hqγ, fun _ he => hc he⟩
    by_cases hess : Y.EssNonIso a q
    · rcases SideSys.cert_one hY hQ hlam hq hess with hc | hc
      · exact none_case (fun _ => hc)
      · refine ⟨[q], by simp, fun c hc' => by rw [List.mem_singleton.mp hc']; exact hq, ?_⟩
        intro γ hγ q' hq'
        have e : q' = q := Option.some.inj (hq'.symm.trans hq)
        rw [e]
        have hqγ : q ∈ γ := (hγ q hq).mpr (by simp)
        exact ⟨fun _ => ⟨hess, hc⟩, fun hn => absurd hqγ hn⟩
    · exact none_case (fun he => absurd he hess)
  · refine ⟨[], List.nodup_nil, by simp, ?_⟩
    intro γ _ q' hq'
    exact absurd ⟨q', hq'⟩ h

theorem SideSys.exists_adm [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1)) (a : ι) :
    ∃ γ, Y.Adm lam m a γ := by
  have hnd := hY.nodup
  obtain ⟨R, nR, sR, hR⟩ := SideSys.adm_choice hY hQ hlam a
  obtain ⟨Lf, nL, sL, hLf⟩ := SideSys.adm_choice hY.rev hQ.rev hlam a
  have rv : ∀ c, succOf a Y.rev.labels = some c ↔ succOf c Y.labels = some a := by
    intro c
    show succOf a Y.labels.reverse = some c ↔ succOf c Y.labels = some a
    exact succOf_reverse hnd
  have sL' : ∀ c ∈ Lf, succOf c Y.labels = some a := fun c hc => (rv c).mp (sL c hc)
  have hdis : ∀ c, c ∈ Lf → c ∈ R → False :=
    fun c h1 h2 => succOf_asymm Y.labels hnd (sL' c h1) (sR c h2)
  refine ⟨Lf ++ R, List.Nodup.append nL nR (fun c h1 h2 => hdis c h1 h2), ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact succOf_mem_self _ (sL' c h)
    · exact succOf_mem _ (sR c h)
  · intro hm
    rcases List.mem_append.mp hm with h | h
    · exact succOf_ne Y.labels hnd (sL' a h) rfl
    · exact succOf_ne Y.labels hnd (sR a h) rfl
  · apply hR
    intro q hq
    constructor
    · intro hm
      rcases List.mem_append.mp hm with h | h
      · exact absurd hq (succOf_asymm Y.labels hnd (sL' q h))
      · exact h
    · intro hm
      exact List.mem_append_right _ hm
  · apply hLf
    intro p hp
    have hp' : succOf p Y.labels = some a := (rv p).mp hp
    constructor
    · intro hm
      rcases List.mem_append.mp hm with h | h
      · exact h
      · exact absurd (sR p h) (succOf_asymm Y.labels hnd hp')
    · intro hm
      exact List.mem_append_left _ hm

def SideSys.LenU [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (a : ι) (N : ℕ) : Prop :=
  ∃ γ z B, Y.Adm lam m a γ ∧ Y.Side γ a z B ∧ z.length = N

def SideSys.LenV [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (a : ι) (N : ℕ) : Prop :=
  ∃ γ z B, Y.Adm lam m a γ ∧ Y.Side (a :: γ) a z B ∧ z.length = N

def SideSys.MinU [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (a : ι) (N : ℕ) : Prop :=
  LeastOf (Y.LenU lam m a) N

def SideSys.MinV [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (a : ι) (N : ℕ) : Prop :=
  LeastOf (Y.LenV lam m a) N

theorem SideSys.exists_minU [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1)) {a : ι}
    (hal : a ∈ Y.labels) : ∃ N, Y.MinU lam m a N := by
  obtain ⟨γ, nγ, lγ, haγ, h4, h5⟩ := SideSys.exists_adm hY hQ hlam a
  obtain ⟨z, B, hz⟩ := hY.exists_side hal nγ
  have hne : ∃ N, Y.LenU lam m a N := ⟨z.length, γ, z, B, ⟨nγ, lγ, haγ, h4, h5⟩, hz, rfl⟩
  exact exists_leastOf hne

theorem SideSys.exists_minV [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1)) {a : ι}
    (hal : a ∈ Y.labels) : ∃ N, Y.MinV lam m a N := by
  obtain ⟨γ, nγ, lγ, haγ, h4, h5⟩ := SideSys.exists_adm hY hQ hlam a
  obtain ⟨z, B, hz⟩ := hY.exists_side hal (List.nodup_cons.mpr ⟨haγ, nγ⟩)
  have hne : ∃ N, Y.LenV lam m a N := ⟨z.length, γ, z, B, ⟨nγ, lγ, haγ, h4, h5⟩, hz, rfl⟩
  exact exists_leastOf hne

def SideSys.WinsU [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (tieU : Prop) (a : ι) :
    Prop :=
  ∃ NU NV, Y.MinU lam m a NU ∧ Y.MinV lam m a NV ∧ (NU < NV ∨ (NU = NV ∧ tieU))

def SideSys.WinsV [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (tieU : Prop) (a : ι) :
    Prop :=
  ∃ NU NV, Y.MinU lam m a NU ∧ Y.MinV lam m a NV ∧ (NV < NU ∨ (NU = NV ∧ ¬ tieU))

theorem SideSys.winner_exists [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1)) {a : ι}
    (hal : a ∈ Y.labels) (tieU : Prop) : Y.WinsU lam m tieU a ∨ Y.WinsV lam m tieU a := by
  obtain ⟨NU, hU⟩ := SideSys.exists_minU hY hQ hlam hal
  obtain ⟨NV, hV⟩ := SideSys.exists_minV hY hQ hlam hal
  rcases Nat.lt_trichotomy NU NV with h | h | h
  · exact Or.inl ⟨NU, NV, hU, hV, Or.inl h⟩
  · by_cases ht : tieU
    · exact Or.inl ⟨NU, NV, hU, hV, Or.inr ⟨h, ht⟩⟩
    · exact Or.inr ⟨NU, NV, hU, hV, Or.inr ⟨h, ht⟩⟩
  · exact Or.inr ⟨NU, NV, hU, hV, Or.inl h⟩

theorem SideSys.not_winsU_and_winsV [DecidableEq ι] {Y : SideSys ι α} {lam m : ℕ → ℕ}
    {tieU : Prop} {a : ι} (h : Y.WinsU lam m tieU a) (h' : Y.WinsV lam m tieU a) : False := by
  obtain ⟨NU, NV, hU, hV, h1⟩ := h
  obtain ⟨NU', NV', hU', hV', h2⟩ := h'
  have e1 : NU = NU' := LeastOf.unique hU hU'
  have e2 : NV = NV' := LeastOf.unique hV hV'
  rw [← e1, ← e2] at h2
  rcases h1 with h1 | ⟨h1, t1⟩
  · rcases h2 with h2 | ⟨h2, -⟩
    · omega
    · omega
  · rcases h2 with h2 | ⟨-, t2⟩
    · omega
    · exact t2 t1

theorem SideSys.lenU_rev [DecidableEq ι] {Y : SideSys ι α} {lam m : ℕ → ℕ} {a : ι} {N : ℕ} :
    Y.rev.LenU lam m a N ↔ Y.LenU lam m a N := by
  constructor
  · rintro ⟨γ, z, B, hA, hS, hl⟩
    exact ⟨γ, z, B, SideSys.adm_rev.mp hA, hS, hl⟩
  · rintro ⟨γ, z, B, hA, hS, hl⟩
    exact ⟨γ, z, B, SideSys.adm_rev.mpr hA, hS, hl⟩

theorem SideSys.lenV_rev [DecidableEq ι] {Y : SideSys ι α} {lam m : ℕ → ℕ} {a : ι} {N : ℕ} :
    Y.rev.LenV lam m a N ↔ Y.LenV lam m a N := by
  constructor
  · rintro ⟨γ, z, B, hA, hS, hl⟩
    exact ⟨γ, z, B, SideSys.adm_rev.mp hA, hS, hl⟩
  · rintro ⟨γ, z, B, hA, hS, hl⟩
    exact ⟨γ, z, B, SideSys.adm_rev.mpr hA, hS, hl⟩

theorem SideSys.minU_rev [DecidableEq ι] {Y : SideSys ι α} {lam m : ℕ → ℕ} {a : ι} {N : ℕ} :
    Y.rev.MinU lam m a N ↔ Y.MinU lam m a N := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨SideSys.lenU_rev.mp h1, fun k hk => h2 k (SideSys.lenU_rev.mpr hk)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨SideSys.lenU_rev.mpr h1, fun k hk => h2 k (SideSys.lenU_rev.mp hk)⟩

theorem SideSys.minV_rev [DecidableEq ι] {Y : SideSys ι α} {lam m : ℕ → ℕ} {a : ι} {N : ℕ} :
    Y.rev.MinV lam m a N ↔ Y.MinV lam m a N := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨SideSys.lenV_rev.mp h1, fun k hk => h2 k (SideSys.lenV_rev.mpr hk)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨SideSys.lenV_rev.mpr h1, fun k hk => h2 k (SideSys.lenV_rev.mp hk)⟩

theorem SideSys.winsU_rev [DecidableEq ι] {Y : SideSys ι α} {lam m : ℕ → ℕ} {tieU : Prop}
    {a : ι} : Y.rev.WinsU lam m tieU a ↔ Y.WinsU lam m tieU a := by
  constructor
  · rintro ⟨NU, NV, hU, hV, h⟩
    exact ⟨NU, NV, SideSys.minU_rev.mp hU, SideSys.minV_rev.mp hV, h⟩
  · rintro ⟨NU, NV, hU, hV, h⟩
    exact ⟨NU, NV, SideSys.minU_rev.mpr hU, SideSys.minV_rev.mpr hV, h⟩

theorem SideSys.winsV_rev [DecidableEq ι] {Y : SideSys ι α} {lam m : ℕ → ℕ} {tieU : Prop}
    {a : ι} : Y.rev.WinsV lam m tieU a ↔ Y.WinsV lam m tieU a := by
  constructor
  · rintro ⟨NU, NV, hU, hV, h⟩
    exact ⟨NU, NV, SideSys.minU_rev.mp hU, SideSys.minV_rev.mp hV, h⟩
  · rintro ⟨NU, NV, hU, hV, h⟩
    exact ⟨NU, NV, SideSys.minU_rev.mpr hU, SideSys.minV_rev.mpr hV, h⟩

theorem SideSys.uncertR_long [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ}
    {a q : ι} {f : Bool} (h : Y.UncertR lam m a q f) :
    ∃ γ z B, γ.Nodup ∧ (∀ c ∈ γ, c ∈ Y.labels) ∧ (q ∈ γ ↔ f = true) ∧ Y.Side γ q z B ∧
      lam (m 1) * B < 2 * z.length := by
  have hnd := hY.nodup
  obtain ⟨seq, σ, hcand, h0, h1, hf⟩ := h
  have h2 := hcand.common.two
  have nσ := hcand.common.nodup
  have lσ : ∀ c ∈ σ, c ∈ Y.labels :=
    fun c hc => hcand.common.consecutive.subset (hcand.common.sub c hc)
  rcases Nat.lt_or_ge 2 seq.length with h3 | h3
  ·
    obtain ⟨a₂, ha₂⟩ : ∃ c, seq[2]? = some c := ⟨_, List.getElem?_eq_getElem h3⟩
    have e21 : 2 - 1 = 1 := rfl
    have h1' : seq[2 - 1]? = some q := by
      rw [e21]
      exact h1
    obtain ⟨z, B, hz, hgt⟩ := hcand.common.c4 2 a₂ q (Nat.le_refl 2) ha₂ h1'
    rw [e21] at hgt
    have hgt' : lam (m 1) * B < 2 * z.length := hgt
    obtain ⟨d, hd⟩ := getElem?_of_infix hcand.common.consecutive
    have hne : q ≠ a₂ := by
      intro e
      have l1 := hd 1 q h1
      have l2 := hd 2 a₂ ha₂
      rw [← e] at l2
      have e' := nodup_getElem?_inj Y.labels _ _ hnd l1 l2
      omega
    have ha₂l : a₂ ∈ Y.labels := List.mem_of_getElem? (hd 2 a₂ ha₂)
    refine ⟨toggle a₂ σ, z, B, toggle_nodup nσ, ?_, (mem_toggle_of_ne hne).trans hf, hz, hgt'⟩
    intro c hc
    exact (mem_of_mem_toggle hc).elim (fun e => by rw [e]; exact ha₂l) (lσ c)
  ·
    have e : seq.length - 1 = 1 := by omega
    have hlast : seq.getLast? = some q := by
      rw [List.getLast?_eq_getElem?, e]
      exact h1
    obtain ⟨z, B, hz, hcmp⟩ := hcand.last q hlast
    rw [e] at hcmp
    exact ⟨σ, z, B, nσ, lσ, hf, hz, cmp_false.mp hcmp⟩

theorem SideSys.lemma_5_17 [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1)) {a q : ι}
    (hs01 : succOf a Y.labels = some q) (hc1 : Y.EssNonIso a q) (tieU : Prop) :
    (Y.WinsU lam m tieU q → Y.CertR lam m a q false) ∧
      (Y.WinsV lam m tieU q → Y.CertR lam m a q true) := by
  have hql : q ∈ Y.labels := succOf_mem _ hs01
  constructor
  · rintro ⟨NU, NV, hU, hV, hwin⟩
    rcases SideSys.certR_or_uncertR hY lam m hs01 hc1 false with hc | hu
    · exact hc
    · exfalso
      obtain ⟨γ, z, B, nγ, lγ, hqγ, hz, hlong⟩ := SideSys.uncertR_long hY hu
      have hqγ' : q ∉ γ := fun hm => by
        have h1 := hqγ.mp hm
        simp at h1
      obtain ⟨⟨γu, zu, Bu, ⟨nu, lu, hqu, -, -⟩, hSu, hlu⟩, -⟩ := hU
      obtain ⟨⟨γv, zv, Bv, ⟨nv0, lv0, hqv, -, -⟩, hSv, hlv⟩, -⟩ := hV
      have nv : (q :: γv).Nodup := List.nodup_cons.mpr ⟨hqv, nv0⟩
      have lv : ∀ x ∈ q :: γv, x ∈ Y.labels := fun x hx =>
        (List.mem_cons.mp hx).elim (fun e => by rw [e]; exact hql) (lv0 x)
      have key := SideSys.long_side hY hQ hql hlam nγ lγ hz hlong nu nv lu lv
        ⟨fun hm => absurd hm hqu, fun hm => absurd hm hqγ'⟩
        (fun hiff => hqγ' (hiff.mp (by simp))) hSu hSv
      rcases hwin with h | ⟨h, -⟩
      · omega
      · omega
  · rintro ⟨NU, NV, hU, hV, hwin⟩
    rcases SideSys.certR_or_uncertR hY lam m hs01 hc1 true with hc | hu
    · exact hc
    · exfalso
      obtain ⟨γ, z, B, nγ, lγ, hqγ, hz, hlong⟩ := SideSys.uncertR_long hY hu
      have hqγ' : q ∈ γ := hqγ.mpr rfl
      obtain ⟨⟨γu, zu, Bu, ⟨nu, lu, hqu, -, -⟩, hSu, hlu⟩, -⟩ := hU
      obtain ⟨⟨γv, zv, Bv, ⟨nv0, lv0, hqv, -, -⟩, hSv, hlv⟩, -⟩ := hV
      have nv : (q :: γv).Nodup := List.nodup_cons.mpr ⟨hqv, nv0⟩
      have lv : ∀ x ∈ q :: γv, x ∈ Y.labels := fun x hx =>
        (List.mem_cons.mp hx).elim (fun e => by rw [e]; exact hql) (lv0 x)
      have key := SideSys.long_side hY hQ hql hlam nγ lγ hz hlong nv nu lv lu
        ⟨fun _ => hqγ', fun _ => by simp⟩
        (fun hiff => hqu (hiff.mpr hqγ')) hSv hSu
      rcases hwin with h | ⟨h, -⟩
      · omega
      · omega

theorem SideSys.lemma_5_17_left [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1)) {a p : ι}
    (hsMid : succOf p Y.labels = some a) (hc1 : Y.EssNonIso a p) (tieU : Prop) :
    (Y.WinsU lam m tieU p → Y.rev.CertR lam m a p false) ∧
      (Y.WinsV lam m tieU p → Y.rev.CertR lam m a p true) := by
  have hs : succOf a Y.rev.labels = some p := by
    show succOf a Y.labels.reverse = some p
    exact (succOf_reverse hY.nodup).mpr hsMid
  have h := SideSys.lemma_5_17 hY.rev hQ.rev hlam hs hc1 tieU
  exact ⟨fun hw => h.1 (SideSys.winsU_rev.mpr hw), fun hw => h.2 (SideSys.winsV_rev.mpr hw)⟩

theorem TState.sys_quant [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) (hBd : s.Bounded C) :
    (s.sys C).Quant C.n (C.S + C.τ + 1) (2 * C.S) where
  two := by
    intro a hal σ γ nσ nγ lσ lγ ha z₁ z₂ B₁ B₂ h₁ h₂
    have hal' : a ∈ s.labels := hal
    obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists hs hal'
    by_cases haσ : a ∈ σ
    · obtain ⟨e1, -, h⟩ := TState.side_two_vv_sharp hC hS1 hSle hτS hs hnd nσ nγ haσ (ha.mp haσ) lσ lγ ho
        (hBd a hal' P x k y S b ho) (TState.nbBound_of_bounded hBd a) h₁ h₂
      rw [e1]
      have e : (C.S + C.τ + 1) * b.length = C.S * b.length + (C.τ + 1) * b.length := by ring
      omega
    · obtain ⟨e1, -, h⟩ := TState.side_two_uu hC hS1 hSle hτS hs hnd nσ nγ haσ
        (fun h => haσ (ha.mpr h)) ho h₁ h₂
      rw [e1]
      have e : (C.S + C.τ + 1) * b.length = C.S * b.length + (C.τ + 1) * b.length := by ring
      omega
  compl := by
    intro a hal ρ nρ lρ haρ z u B B' hz hu
    have hal' : a ∈ s.labels := hal
    obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists hs hal'
    obtain ⟨P₁, x₁, y₁, S₁, b₁, ho₁, hB, h1, h2⟩ := TState.side_hat_data hC hS1 hSle hτS hs nρ haρ ho hz
    have hne : a ∉ ρ.erase a := not_mem_erase_self nρ a
    obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, ho₂, hu2, -⟩ := (TState.side_of_not_mem hne).mp hu
    obtain ⟨-, ex, ek, ey, -, -⟩ := TState.occ_unique hC ho₁ ho₂
    have hul : u.length = (x₁ ++ k ++ y₁).length := by
      rw [hu2, ex, ek, ey]
    have e : 2 * C.S * b.length = 2 * (C.S * b.length) := Nat.mul_assoc _ _ _
    rw [hB, hul]
    constructor <;> omega

end BurnsideOdd
