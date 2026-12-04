import BurnsideOdd.HatFrozen
import BurnsideOdd.Lemma62

namespace BurnsideOdd

variable {α ι : Type*}

theorem lin_S (S τ b : ℕ) :
    (5 * S + 3 * τ + 5) * b = 5 * (S * b) + 3 * (τ * b) + 5 * b ∧
    (4 * S + 2 * τ + 4) * b = 4 * (S * b) + 2 * (τ * b) + 4 * b ∧
    (3 * S + τ + 3) * b = 3 * (S * b) + τ * b + 3 * b ∧
    (2 * S + τ + 2) * b = 2 * (S * b) + τ * b + 2 * b ∧
    (2 * S + 3 * τ + 4) * b = 2 * (S * b) + 3 * (τ * b) + 4 * b ∧
    (τ + 1) * b = τ * b + b ∧
    (S + (τ + 1)) * b = S * b + (τ + 1) * b ∧
    (4 * S + 3 * τ + 3) * b = 4 * (S * b) + 3 * (τ * b) + 3 * b ∧
    (3 * S + 2 * τ + 2) * b = 3 * (S * b) + 2 * (τ * b) + 2 * b ∧
    (2 * S + τ + 1) * b = 2 * (S * b) + τ * b + b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem tauS_mul {S τ : ℕ} (h : τ ≤ 2 * S + 2) (b : ℕ) : τ * b ≤ 2 * (S * b) + 2 * b := by
  have h0 := Nat.mul_le_mul_right b h
  have e : (2 * S + 2) * b = 2 * (S * b) + 2 * b := by ring
  omega

theorem succOf_cons_ne [DecidableEq ι] {c m : ι} (h : c ≠ m) (l : List ι) :
    succOf m (c :: l) = succOf m l := by
  simp only [succOf, h, ↓reduceIte]

theorem succOf_cons_self [DecidableEq ι] (m : ι) (l : List ι) :
    succOf m (m :: l) = l.head? := by
  simp only [succOf, ↓reduceIte]

theorem before_cons_ne [DecidableEq ι] {c i : ι} (h : c ≠ i) (j : ι) (l : List ι) :
    Before i j (c :: l) ↔ Before i j l := by
  simp only [Before, h, ↓reduceIte]

theorem before_cons_self [DecidableEq ι] (i j : ι) (l : List ι) :
    Before i j (i :: l) ↔ j ∈ l := by
  simp only [Before, ↓reduceIte]

theorem succOf_ne_head [DecidableEq ι] {b i : ι} {l : List ι} (hnd : l.Nodup)
    (hh : l.head? = some i) : succOf b l ≠ some i := by
  cases l with
  | nil => simp at hh
  | cons e l =>
    have he : e = i := by simpa using hh
    obtain ⟨he', -⟩ := List.nodup_cons.mp hnd
    intro hb
    apply he'
    rw [he]
    by_cases heb : e = b
    · rw [heb, succOf_cons_self] at hb
      cases l with
      | nil => simp at hb
      | cons f l =>
        have hf : f = i := by simpa using hb
        simp [hf]
    · rw [succOf_cons_ne heb] at hb
      exact succOf_mem _ hb

theorem succOf_inj [DecidableEq ι] {a b i : ι} :
    ∀ l : List ι, l.Nodup → succOf a l = some i → succOf b l = some i → a = b := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp [succOf] at h
  | cons c l ih =>
    intro hnd ha hb
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    by_cases hca : c = a
    · by_cases hcb : c = b
      · exact hca.symm.trans hcb
      · rw [hca, succOf_cons_self] at ha
        rw [succOf_cons_ne hcb] at hb
        exact (succOf_ne_head hl ha hb).elim
    · by_cases hcb : c = b
      · rw [succOf_cons_ne hca] at ha
        rw [hcb, succOf_cons_self] at hb
        exact (succOf_ne_head hl hb ha).elim
      · rw [succOf_cons_ne hca] at ha
        rw [succOf_cons_ne hcb] at hb
        exact ih hl ha hb

theorem before_erase [DecidableEq ι] {i j ℓ : ι} (hi : ℓ ≠ i) (hj : ℓ ≠ j) :
    ∀ l : List ι, Before i j l → Before i j (l.erase ℓ) := by
  intro l
  induction l with
  | nil =>
    intro h
    simp only [Before] at h
  | cons c l ih =>
    intro h
    by_cases hcℓ : c = ℓ
    · subst hcℓ
      have e1 : (c :: l).erase c = l := by simp
      rw [e1]
      exact (before_cons_ne hi j l).mp h
    · have e2 : (c :: l).erase ℓ = c :: l.erase ℓ := by simp [hcℓ]
      rw [e2]
      by_cases hci : c = i
      · subst hci
        rw [before_cons_self] at h ⊢
        exact (List.mem_erase_of_ne (Ne.symm hj)).mpr h
      · rw [before_cons_ne hci] at h ⊢
        exact ih h

theorem before_total [DecidableEq ι] {i j : ι} :
    ∀ l : List ι, i ∈ l → j ∈ l → i ≠ j → Before i j l ∨ Before j i l := by
  intro l
  induction l with
  | nil =>
    intro h
    simp at h
  | cons c l ih =>
    intro hi hj hij
    by_cases hci : c = i
    · left
      rw [hci, before_cons_self]
      rcases List.mem_cons.mp hj with e | e
      · exact (hij (e.trans hci).symm).elim
      · exact e
    · by_cases hcj : c = j
      · right
        rw [hcj, before_cons_self]
        rcases List.mem_cons.mp hi with e | e
        · exact (hij (e.trans hcj)).elim
        · exact e
      · have hi' : i ∈ l := by
          rcases List.mem_cons.mp hi with e | e
          · exact (hci e.symm).elim
          · exact e
        have hj' : j ∈ l := by
          rcases List.mem_cons.mp hj with e | e
          · exact (hcj e.symm).elim
          · exact e
        rcases ih hi' hj' hij with h | h
        · left
          rw [before_cons_ne hci]
          exact h
        · right
          rw [before_cons_ne hcj]
          exact h

theorem exists_succOf_eq [DecidableEq ι] {i : ι} :
    ∀ (l : List ι) (e : ι), (e :: l).Nodup → i ∈ l →
      ∃ p, p ∈ e :: l ∧ succOf p (e :: l) = some i := by
  intro l
  induction l with
  | nil =>
    intro e _ h
    simp at h
  | cons c l ih =>
    intro e hnd hi
    obtain ⟨he, hl⟩ := List.nodup_cons.mp hnd
    by_cases hci : c = i
    · refine ⟨e, by simp, ?_⟩
      rw [succOf_cons_self]
      simp [hci]
    · have hi' : i ∈ l := by
        rcases List.mem_cons.mp hi with h | h
        · exact (hci h.symm).elim
        · exact h
      obtain ⟨p, hp, hsp⟩ := ih c hl hi'
      have hep : e ≠ p := fun h => he (by rw [h]; exact hp)
      refine ⟨p, List.mem_cons_of_mem _ hp, ?_⟩
      rw [succOf_cons_ne hep]
      exact hsp

theorem before_pred_cases [DecidableEq ι] {ℓ i : ι} :
    ∀ l : List ι, l.Nodup → Before ℓ i l →
      succOf ℓ l = some i ∨ ∃ p, succOf p l = some i ∧ Before ℓ p l := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp only [Before] at h
  | cons c l ih =>
    intro hnd h
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    by_cases hcℓ : c = ℓ
    · subst hcℓ
      rw [before_cons_self] at h
      cases l with
      | nil => simp at h
      | cons e l =>
        by_cases hei : e = i
        · left
          rw [succOf_cons_self]
          simp [hei]
        · right
          have hi' : i ∈ l := by
            rcases List.mem_cons.mp h with h' | h'
            · exact (hei h'.symm).elim
            · exact h'
          obtain ⟨p, hp, hsp⟩ := exists_succOf_eq l e hl hi'
          have hcp : c ≠ p := fun h' => hc (by rw [h']; exact hp)
          refine ⟨p, ?_, ?_⟩
          · rw [succOf_cons_ne hcp]
            exact hsp
          · rw [before_cons_self]
            exact hp
    · rw [before_cons_ne hcℓ] at h
      rcases ih hl h with h1 | ⟨p, hsp, hbp⟩
      · left
        rw [succOf_cons_ne hcℓ]
        exact h1
      · right
        have hp : p ∈ l := (before_mem _ hbp).2
        have hcp : c ≠ p := fun h' => hc (by rw [h']; exact hp)
        refine ⟨p, ?_, ?_⟩
        · rw [succOf_cons_ne hcp]
          exact hsp
        · rw [before_cons_ne hcℓ]
          exact hbp

theorem before_succ_cases [DecidableEq ι] {i ℓ : ι} :
    ∀ l : List ι, l.Nodup → Before i ℓ l →
      succOf i l = some ℓ ∨ ∃ q, succOf i l = some q ∧ Before q ℓ l := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp only [Before] at h
  | cons c l ih =>
    intro hnd h
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    by_cases hci : c = i
    · subst hci
      rw [before_cons_self] at h
      cases l with
      | nil => simp at h
      | cons e l =>
        by_cases heℓ : e = ℓ
        · left
          rw [succOf_cons_self]
          simp [heℓ]
        · right
          have hℓ' : ℓ ∈ l := by
            rcases List.mem_cons.mp h with h' | h'
            · exact (heℓ h'.symm).elim
            · exact h'
          have hce : c ≠ e := fun h' => hc (by rw [h']; simp)
          refine ⟨e, succOf_cons_self _ _, ?_⟩
          rw [before_cons_ne hce, before_cons_self]
          exact hℓ'
    · rw [before_cons_ne hci] at h
      rcases ih hl h with h1 | ⟨q, hsq, hbq⟩
      · left
        rw [succOf_cons_ne hci]
        exact h1
      · right
        have hq : q ∈ l := (before_mem _ hbq).1
        have hcq : c ≠ q := fun h' => hc (by rw [h']; exact hq)
        refine ⟨q, ?_, ?_⟩
        · rw [succOf_cons_ne hci]
          exact hsq
        · rw [before_cons_ne hcq]
          exact hbq

theorem succOf_of_erase [DecidableEq ι] {ℓ p i : ι} {l : List ι} (hnd : l.Nodup)
    (hpi : succOf p l = some i) (h : succOf ℓ (l.erase p) = some i) : succOf ℓ l = some p := by
  have hℓ : ℓ ∈ l.erase p := succOf_mem_self _ h
  have hℓp : ℓ ≠ p := (hnd.mem_erase_iff.mp hℓ).1
  by_contra hx
  have h2 : succOf ℓ (l.erase p) = succOf ℓ l := succOf_erase (Ne.symm hℓp) l hx
  rw [h2] at h
  exact hℓp (succOf_inj l hnd h hpi)

theorem occAux_mem [DecidableEq ι] {C : RankCtx α} {m : ι} {P x k y S b : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α),
      OccAux C m P x k y S b pre g t → m ∈ t.map (fun p => p.1) := by
  intro t
  induction t with
  | nil =>
    intro pre g h
    simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro pre g h
    by_cases hℓ : ℓ = m
    · simp [hℓ]
    · rw [occAux_tail C hℓ] at h
      exact List.mem_cons_of_mem _ (ih _ _ h)

theorem TState.mem_labels_run [DecidableEq ι] (C : RankCtx α) {a : ι} :
    ∀ (σ : List ι) (s : TState ι α), a ∉ σ → a ∈ s.labels → a ∈ (s.run C σ).labels := by
  intro σ
  induction σ with
  | nil =>
    intro s _ h
    exact h
  | cons c σ ih =>
    intro s ha h
    have hac : a ≠ c := fun e => ha (by simp [e])
    show a ∈ ((s.step C c).run C σ).labels
    exact ih (s.step C c) (fun h' => ha (List.mem_cons_of_mem _ h'))
      (TState.mem_labels_step C h hac)

theorem TState.before_run [DecidableEq ι] (C : RankCtx α) {i j : ι} :
    ∀ (σ : List ι) (s : TState ι α), i ∉ σ → j ∉ σ → Before i j s.labels →
      Before i j (s.run C σ).labels := by
  intro σ
  induction σ with
  | nil =>
    intro s _ _ h
    exact h
  | cons c σ ih =>
    intro s hi hj h
    have hci : c ≠ i := fun e => hi (by simp [e])
    have hcj : c ≠ j := fun e => hj (by simp [e])
    show Before i j ((s.step C c).run C σ).labels
    apply ih (s.step C c) (fun h' => hi (List.mem_cons_of_mem _ h'))
      (fun h' => hj (List.mem_cons_of_mem _ h'))
    rw [TState.labels_step]
    exact before_erase hci hcj _ h

theorem TState.occ_run_len [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {ρ : List ι}
    (hρ : ρ.Nodup) (hiρ : i ∉ ρ) {P₀ x₀ k₀ y₀ S₀ b₀ : List α}
    (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀) {P x k y S b : List α}
    (h₁ : (s.run C ρ).Occ C i P x k y S b) :
    b.length = b₀.length ∧
      (x ++ k ++ y).length < (x₀ ++ k₀ ++ y₀).length + 2 * (C.S * b₀.length + (C.τ + 1) * b₀.length) ∧
      ((∀ ℓ ∈ ρ, succOf i s.labels ≠ some ℓ) →
        (x ++ k ++ y).length < (x₀ ++ k₀ ++ y₀).length + (C.S * b₀.length + (C.τ + 1) * b₀.length)) ∧
      ((∀ ℓ ∈ ρ, succOf ℓ s.labels ≠ some i) →
        (x ++ k ++ y).length < (x₀ ++ k₀ ++ y₀).length + (C.S * b₀.length + (C.τ + 1) * b₀.length)) := by
  have hbr := occAux_root _ _ _ h₀
  have hτ1 := hC.tau_pos hbr
  have e1 : (C.τ + 1) * b₀.length = C.τ * b₀.length + b₀.length := by ring
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b₀.length
  have hTm : b₀.length ≤ C.τ * b₀.length := Nat.le_mul_of_pos_left _ hτ1
  obtain ⟨Pr, xr, yr, Sr, br, hor, hbrl, ⟨-, hx2⟩, ⟨-, hy2⟩, hex, hey⟩ :=
    TState.occ_run hC hS1 hSle hτS hρ hiρ s hs h₀
  obtain ⟨-, hxe, hke, hye, -, hble⟩ := TState.occ_unique hC h₁ hor
  rw [hxe, hke, hye]
  refine ⟨by rw [← hble, hbrl], ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro hall
    have h3 := hey hall
    simp only [List.length_append]
    omega
  · intro hall
    have h3 := hex (fun ℓ hℓ e => hall ℓ hℓ (succOf_of_predOf hnd e))
    simp only [List.length_append]
    omega

theorem TState.hat_step_left [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i ℓ : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    {σ : List ι} (hσ : σ.Nodup) (hiσ : i ∉ σ) (hℓσ : ℓ ∉ σ)
    (hbef : Before ℓ i s.labels) (hnp : succOf ℓ s.labels ≠ some i)
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    (hnb : ∀ m Pm xm km ym Sm bm, succOf m s.labels = some i →
      s.Occ C m Pm xm km ym Sm bm →
      (xm ++ km ++ ym).length + (4 * C.S + 3 * C.τ + 3) * bm.length ≤ C.n * bm.length)
    {P x k y S b : List α} (h₁ : (s.run C σ).Occ C i P x k y S b)
    {P' w S' : List α} (hhat₁ : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq kq yq Sq bq : List α} (h₂ : ((s.run C σ).step C ℓ).Occ C i Pq xq kq yq Sq bq)
    {Pq' wq Sq' : List α} (hhat₂ : C.HatOcc Pq (xq ++ kq ++ yq) Sq Pq' wq Sq') :
    wq = w := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b₀.length
  have hst := TState.invG_run hC hS1 hSle hτS σ s hs
  have hndt := TState.labels_run_nodup C σ s hnd
  obtain ⟨hbl, hlen, -, -⟩ := TState.occ_run_len hC hS1 hSle hτS hs hnd hσ hiσ h₀ h₁
  have hμt : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length := by
    rw [hbl]
    omega
  have hbt : Before ℓ i (s.run C σ).labels := TState.before_run C σ s hℓσ hiσ hbef
  obtain ⟨hkk, -⟩ :=
    occAux_step_after (s.run C σ).tail [] (s.run C σ).head hndt hbt h₁ h₂
  rw [hkk] at h₂ hhat₂
  rcases before_pred_cases _ hndt hbt with hsucc | ⟨pt, hpt, hbpt⟩
  ·
    obtain ⟨p, hp, hbp⟩ : ∃ p, succOf p s.labels = some i ∧ Before ℓ p s.labels := by
      rcases before_pred_cases _ hnd hbef with h | h
      · exact (hnp h).elim
      · exact h
    have hℓp : ℓ ≠ p := before_ne _ hnd hbp
    have hℓi : ℓ ≠ i := before_ne _ hnd hbef
    have hpσ : p ∈ σ := by
      by_contra hpn
      have h3 : succOf p (s.run C σ).labels = some i := TState.succOf_run C σ s hpn hiσ hp
      exact hℓp (succOf_inj _ hndt hsucc h3)
    have hrun : s.run C σ = (s.run C (σ.erase p)).step C p := by
      rw [TState.run_perm_of_invG hC hS1 hSle hτS (perm_erase_append hpσ) hσ s hs,
        TState.run_append_singleton]
    have hσ' : (σ.erase p).Nodup := hσ.erase p
    have hpσ' : p ∉ σ.erase p := not_mem_erase_self hσ p
    have hiσ' : i ∉ σ.erase p := fun h => hiσ (List.mem_of_mem_erase h)
    have hℓσ' : ℓ ∉ σ.erase p := fun h => hℓσ (List.mem_of_mem_erase h)
    have hs₀ := TState.invG_run hC hS1 hSle hτS (σ.erase p) s hs
    have hnd₀ := TState.labels_run_nodup C (σ.erase p) s hnd
    have hpi₀ : succOf p (s.run C (σ.erase p)).labels = some i :=
      TState.succOf_run C _ s hpσ' hiσ' hp
    have hℓp₀ : succOf ℓ (s.run C (σ.erase p)).labels = some p := by
      apply succOf_of_erase hnd₀ hpi₀
      rw [← TState.labels_step, ← hrun]
      exact hsucc
    have hpm : p ∈ s.labels := succOf_mem_self _ hp
    obtain ⟨Pp, xp, kp, yp, Sp, bp, hop⟩ := TState.occ_exists hs hpm
    have hμp := hnb p Pp xp kp yp Sp bp hp hop
    have hbpr := occAux_root _ _ _ hop
    have hτp := hC.tau_pos hbpr
    have e1 : (C.τ + 1) * bp.length = C.τ * bp.length + bp.length := by ring
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ bp.length
    have hTm : bp.length ≤ C.τ * bp.length := Nat.le_mul_of_pos_left _ hτp
    obtain ⟨Pa, xa, ya, Sa, ba, hoa, hba, ⟨-, hxa⟩, -, -, hya⟩ :=
      TState.occ_run hC hS1 hSle hτS hσ' hpσ' s hs hop
    have hyae : ya.length = yp.length :=
      hya (fun m hm e => hiσ' (by rw [hp] at e; rw [Option.some.inj e]; exact hm))
    have hσ₂ : (σ.erase p ++ [ℓ]).Nodup :=
      (List.perm_append_singleton ℓ (σ.erase p)).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨hℓσ', hσ'⟩)
    have hpσ₂ : p ∉ σ.erase p ++ [ℓ] := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact hpσ' h
      · exact hℓp (List.mem_singleton.mp h).symm
    have hiσ₂ : i ∉ σ.erase p ++ [ℓ] := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact hiσ' h
      · exact hℓi (List.mem_singleton.mp h).symm
    obtain ⟨Pc, xc, yc, Sc, bc, hoc, hbc, ⟨-, hxc⟩, -, -, hyc⟩ :=
      TState.occ_run hC hS1 hSle hτS hσ₂ hpσ₂ s hs hop
    have hyce : yc.length = yp.length :=
      hyc (fun m hm e => hiσ₂ (by rw [hp] at e; rw [Option.some.inj e]; exact hm))
    rw [TState.run_append_singleton] at hoc
    have hμa : (xa ++ kp ++ ya).length + (3 * C.S + 2 * C.τ + 2) * ba.length ≤ C.n * ba.length := by
      rw [hba]
      simp only [List.length_append] at hμp ⊢
      omega
    have hμc : (xc ++ kp ++ yc).length + (3 * C.S + 2 * C.τ + 2) * bc.length ≤ C.n * bc.length := by
      rw [hbc]
      simp only [List.length_append] at hμp ⊢
      omega
    rw [hrun] at h₁ h₂
    exact TState.compl_frozen_left hC hS1 hSle hτS (s.run C (σ.erase p)) hs₀ hnd₀ hℓp₀ hpi₀ hoa hμa hoc
      hμc h₁ hμt hhat₁ h₂ hhat₂
  · exact TState.compl_step_far_left hC hS1 hSle hτS (s.run C σ) hst hndt hpt hbpt h₁ hμt hhat₁ h₂ hhat₂

theorem TState.hat_step_right [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i ℓ : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    {σ : List ι} (hσ : σ.Nodup) (hiσ : i ∉ σ) (hℓσ : ℓ ∉ σ)
    (hbef : Before i ℓ s.labels) (hnq : succOf i s.labels ≠ some ℓ)
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    (hnb : ∀ m Pm xm km ym Sm bm, succOf i s.labels = some m →
      s.Occ C m Pm xm km ym Sm bm →
      (xm ++ km ++ ym).length + (4 * C.S + 3 * C.τ + 3) * bm.length ≤ C.n * bm.length)
    {P x k y S b : List α} (h₁ : (s.run C σ).Occ C i P x k y S b)
    {P' w S' : List α} (hhat₁ : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq kq yq Sq bq : List α} (h₂ : ((s.run C σ).step C ℓ).Occ C i Pq xq kq yq Sq bq)
    {Pq' wq Sq' : List α} (hhat₂ : C.HatOcc Pq (xq ++ kq ++ yq) Sq Pq' wq Sq') :
    wq = w := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b₀.length
  have hst := TState.invG_run hC hS1 hSle hτS σ s hs
  have hndt := TState.labels_run_nodup C σ s hnd
  obtain ⟨hbl, hlen, -, -⟩ := TState.occ_run_len hC hS1 hSle hτS hs hnd hσ hiσ h₀ h₁
  have hμt : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length := by
    rw [hbl]
    omega
  have hbt : Before i ℓ (s.run C σ).labels := TState.before_run C σ s hiσ hℓσ hbef
  obtain ⟨hkk, -⟩ :=
    occAux_step_before (s.run C σ).tail [] (s.run C σ).head hndt hbt h₁ h₂
  rw [hkk] at h₂ hhat₂
  rcases before_succ_cases _ hndt hbt with hsucc | ⟨qt, hqt, hbqt⟩
  ·
    obtain ⟨q, hq, hbq⟩ : ∃ q, succOf i s.labels = some q ∧ Before q ℓ s.labels := by
      rcases before_succ_cases _ hnd hbef with h | h
      · exact (hnq h).elim
      · exact h
    have hqℓ : q ≠ ℓ := before_ne _ hnd hbq
    have hiℓ : i ≠ ℓ := before_ne _ hnd hbef
    have hqσ : q ∈ σ := by
      by_contra hqn
      have h3 : succOf i (s.run C σ).labels = some q := TState.succOf_run C σ s hiσ hqn hq
      rw [hsucc] at h3
      exact hqℓ (Option.some.inj h3).symm
    have hrun : s.run C σ = (s.run C (σ.erase q)).step C q := by
      rw [TState.run_perm_of_invG hC hS1 hSle hτS (perm_erase_append hqσ) hσ s hs,
        TState.run_append_singleton]
    have hσ' : (σ.erase q).Nodup := hσ.erase q
    have hqσ' : q ∉ σ.erase q := not_mem_erase_self hσ q
    have hiσ' : i ∉ σ.erase q := fun h => hiσ (List.mem_of_mem_erase h)
    have hℓσ' : ℓ ∉ σ.erase q := fun h => hℓσ (List.mem_of_mem_erase h)
    have hs₀ := TState.invG_run hC hS1 hSle hτS (σ.erase q) s hs
    have hnd₀ := TState.labels_run_nodup C (σ.erase q) s hnd
    have hiq₀ : succOf i (s.run C (σ.erase q)).labels = some q :=
      TState.succOf_run C _ s hiσ' hqσ' hq
    have hqℓ₀ : succOf q (s.run C (σ.erase q)).labels = some ℓ := by
      rw [← succOf_erase_succ _ hnd₀ hiq₀, ← TState.labels_step, ← hrun]
      exact hsucc
    have hqm : q ∈ s.labels := succOf_mem _ hq
    obtain ⟨Po, xo, ko, yo, So, bo, hoq⟩ := TState.occ_exists hs hqm
    have hμo := hnb q Po xo ko yo So bo hq hoq
    have hbor := occAux_root _ _ _ hoq
    have hτo := hC.tau_pos hbor
    have e1 : (C.τ + 1) * bo.length = C.τ * bo.length + bo.length := by ring
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ bo.length
    have hTm : bo.length ≤ C.τ * bo.length := Nat.le_mul_of_pos_left _ hτo
    obtain ⟨Pa, xa, ya, Sa, ba, hoa, hba, -, ⟨-, hya⟩, hxa, -⟩ :=
      TState.occ_run hC hS1 hSle hτS hσ' hqσ' s hs hoq
    have hxae : xa.length = xo.length :=
      hxa (fun m hm e => hiσ'
        (by rw [← succOf_inj _ hnd (succOf_of_predOf hnd e) hq]; exact hm))
    have hσ₂ : (σ.erase q ++ [ℓ]).Nodup :=
      (List.perm_append_singleton ℓ (σ.erase q)).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨hℓσ', hσ'⟩)
    have hqσ₂ : q ∉ σ.erase q ++ [ℓ] := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact hqσ' h
      · exact hqℓ (List.mem_singleton.mp h)
    have hiσ₂ : i ∉ σ.erase q ++ [ℓ] := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact hiσ' h
      · exact hiℓ (List.mem_singleton.mp h)
    obtain ⟨Pc, xc, yc, Sc, bc, hoc, hbc, -, ⟨-, hyc⟩, hxc, -⟩ :=
      TState.occ_run hC hS1 hSle hτS hσ₂ hqσ₂ s hs hoq
    have hxce : xc.length = xo.length :=
      hxc (fun m hm e => hiσ₂
        (by rw [← succOf_inj _ hnd (succOf_of_predOf hnd e) hq]; exact hm))
    rw [TState.run_append_singleton] at hoc
    have hμa : (xa ++ ko ++ ya).length + (3 * C.S + 2 * C.τ + 2) * ba.length ≤ C.n * ba.length := by
      rw [hba]
      simp only [List.length_append] at hμo ⊢
      omega
    have hμc : (xc ++ ko ++ yc).length + (3 * C.S + 2 * C.τ + 2) * bc.length ≤ C.n * bc.length := by
      rw [hbc]
      simp only [List.length_append] at hμo ⊢
      omega
    rw [hrun] at h₁ h₂
    exact TState.compl_frozen_right hC hS1 hSle hτS (s.run C (σ.erase q)) hs₀ hnd₀ hiq₀ hqℓ₀ hoa hμa hoc
      hμc h₁ hμt hhat₁ h₂ hhat₂
  · exact TState.compl_step_far_right hC hS1 hSle hτS (s.run C σ) hst hndt hqt hbqt h₁ hμt hhat₁ h₂ hhat₂

def TState.HatAt [DecidableEq ι] (C : RankCtx α) (s : TState ι α) (i : ι) (ρ : List ι)
    (w : List α) : Prop :=
  ∃ P x k y S b P' S', (s.run C ρ).Occ C i P x k y S b ∧ C.HatOcc P (x ++ k ++ y) S P' w S'

structure TState.NbBound [DecidableEq ι] (C : RankCtx α) (s : TState ι α) (i : ι) : Prop where
  nbL : ∀ m Pm xm km ym Sm bm, succOf m s.labels = some i → s.Occ C m Pm xm km ym Sm bm →
    (xm ++ km ++ ym).length + (4 * C.S + 3 * C.τ + 3) * bm.length ≤ C.n * bm.length
  nbR : ∀ m Pm xm km ym Sm bm, succOf i s.labels = some m → s.Occ C m Pm xm km ym Sm bm →
    (xm ++ km ++ ym).length + (4 * C.S + 3 * C.τ + 3) * bm.length ≤ C.n * bm.length

def lbOf [DecidableEq ι] (l : List ι) (i m : ι) : Bool := decide (succOf m l = some i)

def rbOf [DecidableEq ι] (l : List ι) (i m : ι) : Bool := decide (succOf i l = some m)

def nbOf [DecidableEq ι] (l : List ι) (i m : ι) : Bool := lbOf l i m || rbOf l i m

theorem TState.hatAt_exists [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {ρ : List ι}
    (hρ : ρ.Nodup) (hiρ : i ∉ ρ) {P₀ x₀ k₀ y₀ S₀ b₀ : List α}
    (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length) :
    ∃ w, s.HatAt C i ρ w := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b₀.length
  obtain ⟨Pr, xr, yr, Sr, br, hor, -⟩ := TState.occ_run hC hS1 hSle hτS hρ hiρ s hs h₀
  obtain ⟨hbl, hlen, -, -⟩ := TState.occ_run_len hC hS1 hSle hτS hs hnd hρ hiρ h₀ hor
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ hor
  have hst := TState.invG_run hC hS1 hSle hτS ρ s hs
  have hA : Pr ++ (xr ++ k₀ ++ yr) ++ Sr ∈ C.Can := by
    rw [← TState.occ_word hor]
    exact hst.1
  have hbud := TState.occ_budget hC hst hor
  have ebud : (2 * C.S + C.τ + 2) * br.length =
      2 * (C.S * br.length) + C.τ * br.length + 2 * br.length := by ring
  obtain ⟨P', w, S', hw⟩ := hC.hatOcc_exists hA hM hb hfb
    (by simp only [List.length_append]; omega)
    (by have := tauS_mul hτS br.length; omega)
  exact ⟨w, Pr, xr, k₀, yr, Sr, br, P', S', hor, hw⟩

theorem TState.hatAt_unique [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {ρ : List ι}
    (hρ : ρ.Nodup) (hiρ : i ∉ ρ) {P₀ x₀ k₀ y₀ S₀ b₀ : List α}
    (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    {w w' : List α} (h : s.HatAt C i ρ w) (h' : s.HatAt C i ρ w') : w' = w := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b₀.length
  obtain ⟨P, x, k, y, S, b, P', S', ho, hw⟩ := h
  obtain ⟨Q, x₂, k₂, y₂, S₂, b₂, Q', T', ho₂, hw₂⟩ := h'
  obtain ⟨hP, hx, hk, hy, hS, -⟩ := TState.occ_unique hC ho₂ ho
  rw [hP, hx, hk, hy, hS] at hw₂
  obtain ⟨hbl, hlen, -, -⟩ := TState.occ_run_len hC hS1 hSle hτS hs hnd hρ hiρ h₀ ho
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  exact hC.hatOcc_unique hb hfb (by simp only [List.length_append]; omega)
    (by rw [hbl]; omega) hw₂ hw

theorem TState.hatAt_perm [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i : ι} {s : TState ι α} (hs : s.InvG C) {ρ ρ' : List ι} (hp : ρ.Perm ρ')
    (hρ : ρ.Nodup) {w : List α} (h : s.HatAt C i ρ w) : s.HatAt C i ρ' w := by
  unfold TState.HatAt at h ⊢
  rw [← TState.run_perm_of_invG hC hS1 hSle hτS hp hρ s hs]
  exact h

theorem TState.hatAt_step_other [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {i ℓ : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {ρ : List ι} (hρ : ρ.Nodup) (hiρ : i ∉ ρ) (hℓρ : ℓ ∉ ρ) (hℓi : ℓ ≠ i)
    (hℓ : ℓ ∈ s.labels) (hnL : succOf ℓ s.labels ≠ some i) (hnR : succOf i s.labels ≠ some ℓ)
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    (hN : s.NbBound C i) {w w' : List α} (h : s.HatAt C i ρ w)
    (h' : s.HatAt C i (ρ ++ [ℓ]) w') : w' = w := by
  obtain ⟨P, x, k, y, S, b, P', S', ho, hw⟩ := h
  obtain ⟨Q, x₂, k₂, y₂, S₂, b₂, Q', T', ho₂, hw₂⟩ := h'
  rw [TState.run_append_singleton] at ho₂
  have hi : i ∈ s.labels := occAux_mem s.tail [] s.head h₀
  rcases before_total s.labels hℓ hi hℓi with hb | hb
  · exact TState.hat_step_left hC hS1 hSle hτS s hs hnd hρ hiρ hℓρ hb hnL h₀ hμ hN.nbL ho hw ho₂ hw₂
  · exact TState.hat_step_right hC hS1 hSle hτS s hs hnd hρ hiρ hℓρ hb hnR h₀ hμ hN.nbR ho hw ho₂ hw₂

theorem TState.hatAt_append [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    (hN : s.NbBound C i) :
    ∀ (τs ρ₀ : List ι), (ρ₀ ++ τs).Nodup → i ∉ ρ₀ ++ τs →
      (∀ m ∈ τs, m ∈ s.labels ∧ succOf m s.labels ≠ some i ∧ succOf i s.labels ≠ some m) →
      ∀ {w₀ w : List α}, s.HatAt C i ρ₀ w₀ → s.HatAt C i (ρ₀ ++ τs) w → w = w₀ := by
  intro τs
  induction τs with
  | nil =>
    intro ρ₀ hnd' hi _ w₀ w h h'
    rw [List.append_nil] at h' hnd' hi
    exact TState.hatAt_unique hC hS1 hSle hτS hs hnd hnd' hi h₀ hμ h h'
  | cons ℓ τs ih =>
    intro ρ₀ hnd' hi hall w₀ w h h'
    have e : ρ₀ ++ ℓ :: τs = (ρ₀ ++ [ℓ]) ++ τs := by simp
    rw [e] at hnd' hi h'
    have hnd₁ : (ρ₀ ++ [ℓ]).Nodup := hnd'.sublist (List.prefix_append _ _).sublist
    have hi₁ : i ∉ ρ₀ ++ [ℓ] := fun hm => hi (List.mem_append_left _ hm)
    have hc := List.nodup_cons.mp ((List.perm_append_singleton ℓ ρ₀).nodup_iff.mp hnd₁)
    have hiρ : i ∉ ρ₀ := fun hm => hi₁ (List.mem_append_left _ hm)
    have hℓi : ℓ ≠ i := fun e' => hi₁ (by rw [← e']; simp)
    obtain ⟨hℓl, hnL, hnR⟩ := hall ℓ (by simp)
    obtain ⟨w₁, hw₁⟩ := TState.hatAt_exists hC hS1 hSle hτS hs hnd hnd₁ hi₁ h₀ hμ
    have h1 : w₁ = w₀ :=
      TState.hatAt_step_other hC hS1 hSle hτS hs hnd hc.2 hiρ hc.1 hℓi hℓl hnL hnR h₀ hμ hN h hw₁
    rw [← h1]
    exact ih (ρ₀ ++ [ℓ]) hnd' hi (fun m hm => hall m (List.mem_cons_of_mem _ hm)) hw₁ h'

theorem TState.hatAt_filter [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {ρ : List ι}
    (hρ : ρ.Nodup) (hiρ : i ∉ ρ) (hsub : ∀ m ∈ ρ, m ∈ s.labels)
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    (hN : s.NbBound C i) {w w₀ : List α} (h : s.HatAt C i ρ w)
    (h' : s.HatAt C i (ρ.filter (nbOf s.labels i)) w₀) : w = w₀ := by
  have hperm : (ρ.filter (nbOf s.labels i) ++
      ρ.filter (fun m => !nbOf s.labels i m)).Perm ρ := List.filter_append_perm _ _
  have h2 := TState.hatAt_perm hC hS1 hSle hτS hs hperm.symm hρ h
  refine TState.hatAt_append hC hS1 hSle hτS hs hnd h₀ hμ hN _ _ (hperm.nodup_iff.mpr hρ)
    (fun hm => hiρ (hperm.mem_iff.mp hm)) ?_ h' h2
  intro m hm
  obtain ⟨hmρ, hmn⟩ := List.mem_filter.mp hm
  refine ⟨hsub m hmρ, ?_, ?_⟩
  · intro e
    simp [nbOf, lbOf, e] at hmn
  · intro e
    simp [nbOf, rbOf, e] at hmn

theorem mem_filter_nbOf [DecidableEq ι] {l : List ι} (hnd : l.Nodup) {i : ι} {ρ ρ' : List ι}
    (hL : (∃ m ∈ ρ, succOf m l = some i) → ∃ m ∈ ρ', succOf m l = some i)
    (hR : (∃ m ∈ ρ, succOf i l = some m) → ∃ m ∈ ρ', succOf i l = some m)
    {m : ι} (hm : m ∈ ρ.filter (nbOf l i)) : m ∈ ρ'.filter (nbOf l i) := by
  obtain ⟨hmρ, hmn⟩ := List.mem_filter.mp hm
  refine List.mem_filter.mpr ⟨?_, hmn⟩
  simp only [nbOf, lbOf, rbOf, Bool.or_eq_true, decide_eq_true_eq] at hmn
  rcases hmn with e | e
  · obtain ⟨m', hm', e'⟩ := hL ⟨m, hmρ, e⟩
    rw [← succOf_inj _ hnd e' e]
    exact hm'
  · obtain ⟨m', hm', e'⟩ := hR ⟨m, hmρ, e⟩
    rw [e] at e'
    rw [Option.some.inj e']
    exact hm'

theorem TState.hatAt_congr [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {ρ₁ ρ₂ : List ι}
    (hρ₁ : ρ₁.Nodup) (hi₁ : i ∉ ρ₁) (hsub₁ : ∀ m ∈ ρ₁, m ∈ s.labels)
    (hρ₂ : ρ₂.Nodup) (hi₂ : i ∉ ρ₂) (hsub₂ : ∀ m ∈ ρ₂, m ∈ s.labels)
    (hL : (∃ m ∈ ρ₁, succOf m s.labels = some i) ↔ (∃ m ∈ ρ₂, succOf m s.labels = some i))
    (hR : (∃ m ∈ ρ₁, succOf i s.labels = some m) ↔ (∃ m ∈ ρ₂, succOf i s.labels = some m))
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    (hN : s.NbBound C i) {w₁ w₂ : List α} (h₁ : s.HatAt C i ρ₁ w₁)
    (h₂ : s.HatAt C i ρ₂ w₂) : w₂ = w₁ := by
  have hf₁ : (ρ₁.filter (nbOf s.labels i)).Nodup := hρ₁.filter _
  have hf₂ : (ρ₂.filter (nbOf s.labels i)).Nodup := hρ₂.filter _
  have hif₁ : i ∉ ρ₁.filter (nbOf s.labels i) := fun hm => hi₁ (List.mem_filter.mp hm).1
  have hif₂ : i ∉ ρ₂.filter (nbOf s.labels i) := fun hm => hi₂ (List.mem_filter.mp hm).1
  obtain ⟨v₁, hv₁⟩ := TState.hatAt_exists hC hS1 hSle hτS hs hnd hf₁ hif₁ h₀ hμ
  obtain ⟨v₂, hv₂⟩ := TState.hatAt_exists hC hS1 hSle hτS hs hnd hf₂ hif₂ h₀ hμ
  have e₁ : w₁ = v₁ := TState.hatAt_filter hC hS1 hSle hτS hs hnd hρ₁ hi₁ hsub₁ h₀ hμ hN h₁ hv₁
  have e₂ : w₂ = v₂ := TState.hatAt_filter hC hS1 hSle hτS hs hnd hρ₂ hi₂ hsub₂ h₀ hμ hN h₂ hv₂
  have hperm : (ρ₁.filter (nbOf s.labels i)).Perm (ρ₂.filter (nbOf s.labels i)) :=
    (List.perm_ext_iff_of_nodup hf₁ hf₂).mpr
      (fun m => ⟨mem_filter_nbOf hnd hL.mp hR.mp, mem_filter_nbOf hnd hL.mpr hR.mpr⟩)
  have hv₁' := TState.hatAt_perm hC hS1 hSle hτS hs hperm hf₁ hv₁
  have e₃ : v₂ = v₁ := TState.hatAt_unique hC hS1 hSle hτS hs hnd hf₂ hif₂ h₀ hμ hv₁' hv₂
  rw [e₂, e₃, e₁]

theorem TState.hatAt_step_nb [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i m : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {ρ : List ι}
    (hρ : ρ.Nodup) (hiρ : i ∉ ρ) (hmρ : m ∉ ρ)
    (hm : succOf m s.labels = some i ∨ succOf i s.labels = some m)
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    {w w' : List α} (h : s.HatAt C i ρ w) (h' : s.HatAt C i (ρ ++ [m]) w') :
    w.length < w'.length + (C.S * b₀.length + (C.τ + 1) * b₀.length) ∧
      w'.length < w.length + (C.S * b₀.length + (C.τ + 1) * b₀.length) := by
  obtain ⟨P, x, k, y, S, b, P', S', ho, hw⟩ := h
  obtain ⟨Q, x₂, k₂, y₂, S₂, b₂, Q', T', ho₂, hw₂⟩ := h'
  rw [TState.run_append_singleton] at ho₂
  have hbr := occAux_root _ _ _ h₀
  have hτ1 := hC.tau_pos hbr
  have e1 : (C.τ + 1) * b₀.length = C.τ * b₀.length + b₀.length := by ring
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b₀.length
  have hTm : b₀.length ≤ C.τ * b₀.length := Nat.le_mul_of_pos_left _ hτ1
  have hst := TState.invG_run hC hS1 hSle hτS ρ s hs
  have hndt := TState.labels_run_nodup C ρ s hnd
  obtain ⟨hbl, -, hR, hL⟩ := TState.occ_run_len hC hS1 hSle hτS hs hnd hρ hiρ h₀ ho
  rcases hm with hm | hm
  · have hmi : m ≠ i := succOf_ne s.labels hnd hm
    have hlen := hL (fun ℓ hℓ e => hmρ (by rw [← succOf_inj _ hnd e hm]; exact hℓ))
    obtain ⟨Pr, xr, yr, Sr, br, hor, -⟩ :=
      TState.occ_step hC hS1 hSle hτS (Ne.symm hmi) (s.run C ρ) hst ho
    obtain ⟨-, -, hk, -, -, -⟩ := TState.occ_unique hC ho₂ hor
    rw [hk] at ho₂ hw₂
    have hsucc : succOf m (s.run C ρ).labels = some i := TState.succOf_run C ρ s hmρ hiρ hm
    obtain ⟨n1, n2⟩ := TState.compl_step_pred hC hS1 hSle hτS (s.run C ρ) hst hndt hsucc ho
      (by rw [hbl]; omega) hw ho₂ hw₂
    rw [hbl] at n1 n2
    exact ⟨by omega, by omega⟩
  · have hmi : i ≠ m := succOf_ne s.labels hnd hm
    have hlen := hR (fun ℓ hℓ e => hmρ
      (by rw [hm] at e; rw [Option.some.inj e]; exact hℓ))
    obtain ⟨Pr, xr, yr, Sr, br, hor, -⟩ := TState.occ_step hC hS1 hSle hτS hmi (s.run C ρ) hst ho
    obtain ⟨-, -, hk, -, -, -⟩ := TState.occ_unique hC ho₂ hor
    rw [hk] at ho₂ hw₂
    have hsucc : succOf i (s.run C ρ).labels = some m := TState.succOf_run C ρ s hiρ hmρ hm
    obtain ⟨n1, n2⟩ := TState.compl_step_succ hC hS1 hSle hτS (s.run C ρ) hst hndt hsucc ho
      (by rw [hbl]; omega) hw ho₂ hw₂
    rw [hbl] at n1 n2
    exact ⟨by omega, by omega⟩

theorem TState.hatAt_near_L [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {ρ₁ ρ₂ : List ι}
    (hρ₁ : ρ₁.Nodup) (hi₁ : i ∉ ρ₁) (hsub₁ : ∀ m ∈ ρ₁, m ∈ s.labels)
    (hρ₂ : ρ₂.Nodup) (hi₂ : i ∉ ρ₂) (hsub₂ : ∀ m ∈ ρ₂, m ∈ s.labels)
    (hL₁ : ∃ m ∈ ρ₁, succOf m s.labels = some i)
    (hL₂ : ¬ ∃ m ∈ ρ₂, succOf m s.labels = some i)
    (hR : (∃ m ∈ ρ₁, succOf i s.labels = some m) ↔ (∃ m ∈ ρ₂, succOf i s.labels = some m))
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    (hN : s.NbBound C i) {w₁ w₂ : List α} (h₁ : s.HatAt C i ρ₁ w₁)
    (h₂ : s.HatAt C i ρ₂ w₂) :
    w₁.length < w₂.length + (C.S * b₀.length + (C.τ + 1) * b₀.length) ∧
      w₂.length < w₁.length + (C.S * b₀.length + (C.τ + 1) * b₀.length) := by
  obtain ⟨m, hm₁, hm⟩ := hL₁
  have hmρ₂ : m ∉ ρ₂ := fun h => hL₂ ⟨m, h, hm⟩
  have hmi : m ≠ i := succOf_ne s.labels hnd hm
  have hml : m ∈ s.labels := succOf_mem_self _ hm
  have hρ' : (ρ₂ ++ [m]).Nodup :=
    (List.perm_append_singleton m ρ₂).nodup_iff.mpr (List.nodup_cons.mpr ⟨hmρ₂, hρ₂⟩)
  have hi' : i ∉ ρ₂ ++ [m] := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact hi₂ h
    · exact hmi (List.mem_singleton.mp h).symm
  have hsub' : ∀ a ∈ ρ₂ ++ [m], a ∈ s.labels := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hsub₂ a h
    · rw [List.mem_singleton.mp h]
      exact hml
  obtain ⟨w', hw'⟩ := TState.hatAt_exists hC hS1 hSle hτS hs hnd hρ' hi' h₀ hμ
  have hR' : (∃ a ∈ ρ₁, succOf i s.labels = some a) ↔
      (∃ a ∈ ρ₂ ++ [m], succOf i s.labels = some a) := by
    constructor
    · intro h
      obtain ⟨a, ha, e⟩ := hR.mp h
      exact ⟨a, List.mem_append_left _ ha, e⟩
    · intro h
      obtain ⟨a, ha, e⟩ := h
      rcases List.mem_append.mp ha with h' | h'
      · exact hR.mpr ⟨a, h', e⟩
      · exfalso
        rw [List.mem_singleton.mp h'] at e
        exact succOf_asymm _ hnd hm e
  have e : w' = w₁ := TState.hatAt_congr hC hS1 hSle hτS hs hnd hρ₁ hi₁ hsub₁ hρ' hi' hsub'
    ⟨fun _ => ⟨m, by simp, hm⟩, fun _ => ⟨m, hm₁, hm⟩⟩ hR' h₀ hμ hN h₁ hw'
  have hn := TState.hatAt_step_nb hC hS1 hSle hτS hs hnd hρ₂ hi₂ hmρ₂ (Or.inl hm) h₀ hμ h₂ hw'
  rw [e] at hn
  exact ⟨hn.2, hn.1⟩

theorem TState.hatAt_near_R [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {ρ₁ ρ₂ : List ι}
    (hρ₁ : ρ₁.Nodup) (hi₁ : i ∉ ρ₁) (hsub₁ : ∀ m ∈ ρ₁, m ∈ s.labels)
    (hρ₂ : ρ₂.Nodup) (hi₂ : i ∉ ρ₂) (hsub₂ : ∀ m ∈ ρ₂, m ∈ s.labels)
    (hR₁ : ∃ m ∈ ρ₁, succOf i s.labels = some m)
    (hR₂ : ¬ ∃ m ∈ ρ₂, succOf i s.labels = some m)
    (hL : (∃ m ∈ ρ₁, succOf m s.labels = some i) ↔ (∃ m ∈ ρ₂, succOf m s.labels = some i))
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    (hN : s.NbBound C i) {w₁ w₂ : List α} (h₁ : s.HatAt C i ρ₁ w₁)
    (h₂ : s.HatAt C i ρ₂ w₂) :
    w₁.length < w₂.length + (C.S * b₀.length + (C.τ + 1) * b₀.length) ∧
      w₂.length < w₁.length + (C.S * b₀.length + (C.τ + 1) * b₀.length) := by
  obtain ⟨m, hm₁, hm⟩ := hR₁
  have hmρ₂ : m ∉ ρ₂ := fun h => hR₂ ⟨m, h, hm⟩
  have hmi : i ≠ m := succOf_ne s.labels hnd hm
  have hml : m ∈ s.labels := succOf_mem _ hm
  have hρ' : (ρ₂ ++ [m]).Nodup :=
    (List.perm_append_singleton m ρ₂).nodup_iff.mpr (List.nodup_cons.mpr ⟨hmρ₂, hρ₂⟩)
  have hi' : i ∉ ρ₂ ++ [m] := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact hi₂ h
    · exact hmi (List.mem_singleton.mp h)
  have hsub' : ∀ a ∈ ρ₂ ++ [m], a ∈ s.labels := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hsub₂ a h
    · rw [List.mem_singleton.mp h]
      exact hml
  obtain ⟨w', hw'⟩ := TState.hatAt_exists hC hS1 hSle hτS hs hnd hρ' hi' h₀ hμ
  have hL' : (∃ a ∈ ρ₁, succOf a s.labels = some i) ↔
      (∃ a ∈ ρ₂ ++ [m], succOf a s.labels = some i) := by
    constructor
    · intro h
      obtain ⟨a, ha, e⟩ := hL.mp h
      exact ⟨a, List.mem_append_left _ ha, e⟩
    · intro h
      obtain ⟨a, ha, e⟩ := h
      rcases List.mem_append.mp ha with h' | h'
      · exact hL.mpr ⟨a, h', e⟩
      · exfalso
        rw [List.mem_singleton.mp h'] at e
        exact succOf_asymm _ hnd e hm
  have e : w' = w₁ := TState.hatAt_congr hC hS1 hSle hτS hs hnd hρ₁ hi₁ hsub₁ hρ' hi' hsub' hL'
    ⟨fun _ => ⟨m, by simp, hm⟩, fun _ => ⟨m, hm₁, hm⟩⟩ h₀ hμ hN h₁ hw'
  have hn := TState.hatAt_step_nb hC hS1 hSle hτS hs hnd hρ₂ hi₂ hmρ₂ (Or.inr hm) h₀ hμ h₂ hw'
  rw [e] at hn
  exact ⟨hn.2, hn.1⟩

theorem TState.hatAt_near_of_R [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {i : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {ρ₁ ρ₂ : List ι} (hρ₁ : ρ₁.Nodup) (hi₁ : i ∉ ρ₁) (hsub₁ : ∀ m ∈ ρ₁, m ∈ s.labels)
    (hρ₂ : ρ₂.Nodup) (hi₂ : i ∉ ρ₂) (hsub₂ : ∀ m ∈ ρ₂, m ∈ s.labels)
    (hR : (∃ m ∈ ρ₁, succOf i s.labels = some m) ↔ (∃ m ∈ ρ₂, succOf i s.labels = some m))
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    (hN : s.NbBound C i) {w₁ w₂ : List α} (h₁ : s.HatAt C i ρ₁ w₁)
    (h₂ : s.HatAt C i ρ₂ w₂) :
    w₁.length < w₂.length + (C.S * b₀.length + (C.τ + 1) * b₀.length) ∧
      w₂.length < w₁.length + (C.S * b₀.length + (C.τ + 1) * b₀.length) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b₀.length
  have hbr := occAux_root _ _ _ h₀
  have hτ1 := hC.tau_pos hbr
  have hbpos := (hC.root_primitive b₀ hbr).length_pos
  have hTm : b₀.length ≤ C.τ * b₀.length := Nat.le_mul_of_pos_left _ hτ1
  by_cases hL₁ : ∃ m ∈ ρ₁, succOf m s.labels = some i
  · by_cases hL₂ : ∃ m ∈ ρ₂, succOf m s.labels = some i
    · have e := TState.hatAt_congr hC hS1 hSle hτS hs hnd hρ₁ hi₁ hsub₁ hρ₂ hi₂ hsub₂
        ⟨fun _ => hL₂, fun _ => hL₁⟩ hR h₀ hμ hN h₁ h₂
      rw [e]
      exact ⟨by omega, by omega⟩
    · exact TState.hatAt_near_L hC hS1 hSle hτS hs hnd hρ₁ hi₁ hsub₁ hρ₂ hi₂ hsub₂ hL₁ hL₂ hR h₀ hμ hN
        h₁ h₂
  · by_cases hL₂ : ∃ m ∈ ρ₂, succOf m s.labels = some i
    · have h3 := TState.hatAt_near_L hC hS1 hSle hτS hs hnd hρ₂ hi₂ hsub₂ hρ₁ hi₁ hsub₁ hL₂ hL₁ hR.symm
        h₀ hμ hN h₂ h₁
      exact ⟨h3.2, h3.1⟩
    · have e := TState.hatAt_congr hC hS1 hSle hτS hs hnd hρ₁ hi₁ hsub₁ hρ₂ hi₂ hsub₂
        ⟨fun h => (hL₁ h).elim, fun h => (hL₂ h).elim⟩ hR h₀ hμ hN h₁ h₂
      rw [e]
      exact ⟨by omega, by omega⟩

theorem TState.hatAt_near_of_L [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {i : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {ρ₁ ρ₂ : List ι} (hρ₁ : ρ₁.Nodup) (hi₁ : i ∉ ρ₁) (hsub₁ : ∀ m ∈ ρ₁, m ∈ s.labels)
    (hρ₂ : ρ₂.Nodup) (hi₂ : i ∉ ρ₂) (hsub₂ : ∀ m ∈ ρ₂, m ∈ s.labels)
    (hL : (∃ m ∈ ρ₁, succOf m s.labels = some i) ↔ (∃ m ∈ ρ₂, succOf m s.labels = some i))
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    (hN : s.NbBound C i) {w₁ w₂ : List α} (h₁ : s.HatAt C i ρ₁ w₁)
    (h₂ : s.HatAt C i ρ₂ w₂) :
    w₁.length < w₂.length + (C.S * b₀.length + (C.τ + 1) * b₀.length) ∧
      w₂.length < w₁.length + (C.S * b₀.length + (C.τ + 1) * b₀.length) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b₀.length
  have hbr := occAux_root _ _ _ h₀
  have hτ1 := hC.tau_pos hbr
  have hbpos := (hC.root_primitive b₀ hbr).length_pos
  have hTm : b₀.length ≤ C.τ * b₀.length := Nat.le_mul_of_pos_left _ hτ1
  by_cases hR₁ : ∃ m ∈ ρ₁, succOf i s.labels = some m
  · by_cases hR₂ : ∃ m ∈ ρ₂, succOf i s.labels = some m
    · have e := TState.hatAt_congr hC hS1 hSle hτS hs hnd hρ₁ hi₁ hsub₁ hρ₂ hi₂ hsub₂ hL
        ⟨fun _ => hR₂, fun _ => hR₁⟩ h₀ hμ hN h₁ h₂
      rw [e]
      exact ⟨by omega, by omega⟩
    · exact TState.hatAt_near_R hC hS1 hSle hτS hs hnd hρ₁ hi₁ hsub₁ hρ₂ hi₂ hsub₂ hR₁ hR₂ hL h₀ hμ hN
        h₁ h₂
  · by_cases hR₂ : ∃ m ∈ ρ₂, succOf i s.labels = some m
    · have h3 := TState.hatAt_near_R hC hS1 hSle hτS hs hnd hρ₂ hi₂ hsub₂ hρ₁ hi₁ hsub₁ hR₂ hR₁ hL.symm
        h₀ hμ hN h₂ h₁
      exact ⟨h3.2, h3.1⟩
    · have e := TState.hatAt_congr hC hS1 hSle hτS hs hnd hρ₁ hi₁ hsub₁ hρ₂ hi₂ hsub₂ hL
        ⟨fun h => (hR₁ h).elim, fun h => (hR₂ h).elim⟩ h₀ hμ hN h₁ h₂
      rw [e]
      exact ⟨by omega, by omega⟩

theorem TState.hatAt_two [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {ρ₁ ρ₂ : List ι}
    (hρ₁ : ρ₁.Nodup) (hi₁ : i ∉ ρ₁) (hsub₁ : ∀ m ∈ ρ₁, m ∈ s.labels)
    (hρ₂ : ρ₂.Nodup) (hi₂ : i ∉ ρ₂) (hsub₂ : ∀ m ∈ ρ₂, m ∈ s.labels)
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    (hN : s.NbBound C i) {w₁ w₂ : List α} (h₁ : s.HatAt C i ρ₁ w₁)
    (h₂ : s.HatAt C i ρ₂ w₂) :
    w₁.length < w₂.length + 2 * (C.S * b₀.length + (C.τ + 1) * b₀.length) := by
  have hmL : ∀ {ρ : List ι} {m : ι}, m ∈ ρ.filter (lbOf s.labels i) ↔
      m ∈ ρ ∧ succOf m s.labels = some i := by
    intro ρ m
    simp [lbOf]
  have hmR : ∀ {ρ : List ι} {m : ι}, m ∈ ρ.filter (rbOf s.labels i) ↔
      m ∈ ρ ∧ succOf i s.labels = some m := by
    intro ρ m
    simp [rbOf]
  have hmid : (ρ₂.filter (lbOf s.labels i) ++ ρ₁.filter (rbOf s.labels i)).Nodup := by
    refine List.Nodup.append (hρ₂.filter _) (hρ₁.filter _) ?_
    intro m hm hm'
    exact succOf_asymm _ hnd (hmL.mp hm).2 (hmR.mp hm').2
  have himid : i ∉ ρ₂.filter (lbOf s.labels i) ++ ρ₁.filter (rbOf s.labels i) := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact hi₂ (hmL.mp h).1
    · exact hi₁ (hmR.mp h).1
  have hsubm : ∀ m ∈ ρ₂.filter (lbOf s.labels i) ++ ρ₁.filter (rbOf s.labels i),
      m ∈ s.labels := by
    intro m h
    rcases List.mem_append.mp h with h | h
    · exact hsub₂ m (hmL.mp h).1
    · exact hsub₁ m (hmR.mp h).1
  have hLm : (∃ m ∈ ρ₂.filter (lbOf s.labels i) ++ ρ₁.filter (rbOf s.labels i),
      succOf m s.labels = some i) ↔ (∃ m ∈ ρ₂, succOf m s.labels = some i) := by
    constructor
    · intro h
      obtain ⟨m, hm, e⟩ := h
      rcases List.mem_append.mp hm with h' | h'
      · exact ⟨m, (hmL.mp h').1, e⟩
      · exact (succOf_asymm _ hnd e (hmR.mp h').2).elim
    · intro h
      obtain ⟨m, hm, e⟩ := h
      exact ⟨m, List.mem_append_left _ (hmL.mpr ⟨hm, e⟩), e⟩
  have hRm : (∃ m ∈ ρ₁, succOf i s.labels = some m) ↔
      (∃ m ∈ ρ₂.filter (lbOf s.labels i) ++ ρ₁.filter (rbOf s.labels i),
        succOf i s.labels = some m) := by
    constructor
    · intro h
      obtain ⟨m, hm, e⟩ := h
      exact ⟨m, List.mem_append_right _ (hmR.mpr ⟨hm, e⟩), e⟩
    · intro h
      obtain ⟨m, hm, e⟩ := h
      rcases List.mem_append.mp hm with h' | h'
      · exact (succOf_asymm _ hnd (hmL.mp h').2 e).elim
      · exact ⟨m, (hmR.mp h').1, e⟩
  obtain ⟨wm, hwm⟩ := TState.hatAt_exists hC hS1 hSle hτS hs hnd hmid himid h₀ hμ
  have n1 := TState.hatAt_near_of_R hC hS1 hSle hτS hs hnd hρ₁ hi₁ hsub₁ hmid himid hsubm hRm h₀ hμ hN
    h₁ hwm
  have n2 := TState.hatAt_near_of_L hC hS1 hSle hτS hs hnd hmid himid hsubm hρ₂ hi₂ hsub₂ hLm h₀ hμ hN
    hwm h₂
  omega

theorem TState.side_two_vv_sharp [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {a : ι}
    {σ γ : List ι} (hσ : σ.Nodup) (hγ : γ.Nodup) (haσ : a ∈ σ) (haγ : a ∈ γ)
    (hσl : ∀ m ∈ σ, m ∈ s.labels) (hγl : ∀ m ∈ γ, m ∈ s.labels)
    {P x k y S b : List α} (ho : s.Occ C a P x k y S b)
    (hμ : (x ++ k ++ y).length + (4 * C.S + 3 * C.τ + 3) * b.length ≤ C.n * b.length)
    (hN : s.NbBound C a) {z₁ z₂ : List α} {B₁ B₂ : ℕ}
    (h₁ : s.Side C σ a z₁ B₁) (h₂ : s.Side C γ a z₂ B₂) :
    B₁ = b.length ∧ B₂ = b.length ∧ z₁.length < z₂.length + 2 * (C.S * b.length + (C.τ + 1) * b.length) := by
  obtain ⟨hB₁, hB₂, -⟩ := TState.side_two_vv hC hS1 hSle hτS hs hnd hσ hγ haσ haγ ho h₁ h₂
  refine ⟨hB₁, hB₂, ?_⟩
  rw [TState.side_of_mem haσ] at h₁
  rw [TState.side_of_mem haγ] at h₂
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, P₁', S₁', ho₁, hw₁, -⟩ := h₁
  obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, P₂', S₂', ho₂, hw₂, -⟩ := h₂
  exact TState.hatAt_two hC hS1 hSle hτS hs hnd (hσ.erase a) (not_mem_erase_self hσ a)
    (fun m hm => hσl m (List.mem_of_mem_erase hm)) (hγ.erase a) (not_mem_erase_self hγ a)
    (fun m hm => hγl m (List.mem_of_mem_erase hm)) ho hμ hN
    ⟨P₁, x₁, k₁, y₁, S₁, b₁, P₁', S₁', ho₁, hw₁⟩ ⟨P₂, x₂, k₂, y₂, S₂, b₂, P₂', S₂', ho₂, hw₂⟩

end BurnsideOdd
