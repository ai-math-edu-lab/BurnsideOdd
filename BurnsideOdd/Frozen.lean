import BurnsideOdd.Lemma74
import BurnsideOdd.ComplLeft

namespace BurnsideOdd

variable {α ι : Type*}

theorem succOf_of_predOf_aux [DecidableEq ι] {m q : ι} :
    ∀ (l : List ι) (prev : Option ι), l.Nodup → (∀ a, prev = some a → a ∉ l) →
      predOf m prev l = some q → (prev = some q ∧ l.head? = some m) ∨ succOf q l = some m := by
  intro l
  induction l with
  | nil =>
    intro prev _ _ h
    simp [predOf] at h
  | cons c l ih =>
    intro prev hnd hprev h
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    by_cases hcm : c = m
    · simp only [predOf, hcm, ↓reduceIte] at h
      left
      exact ⟨h, by simp [hcm]⟩
    · simp only [predOf, hcm, ↓reduceIte] at h
      right
      rcases ih (some c) hl (fun a ha => by rw [← Option.some.inj ha]; exact hc) h with
        ⟨hcq, hhead⟩ | hs
      · have e : c = q := Option.some.inj hcq
        simp only [succOf, e, ↓reduceIte]
        exact hhead
      · have hq : q ∈ l := succOf_mem_self l hs
        have hcq : c ≠ q := fun e => hc (by rw [e]; exact hq)
        simp only [succOf, hcq, ↓reduceIte]
        exact hs

theorem succOf_of_predOf [DecidableEq ι] {m q : ι} {l : List ι} (hnd : l.Nodup)
    (h : predOf m none l = some q) : succOf q l = some m := by
  rcases succOf_of_predOf_aux l none hnd (fun a ha => by simp at ha) h with ⟨h0, -⟩ | hs
  · simp at h0
  · exact hs

theorem predOf_erase_pred [DecidableEq ι] {m p : ι} :
    ∀ (l : List ι) (prev : Option ι), l.Nodup → succOf p l = some m →
      predOf m prev (l.erase p) = predOf p prev l := by
  intro l
  induction l with
  | nil =>
    intro prev _ h
    simp [succOf] at h
  | cons c l ih =>
    intro prev hnd h
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    by_cases hcp : c = p
    · simp only [succOf, hcp, ↓reduceIte] at h
      cases l with
      | nil => simp at h
      | cons d l =>
        have hd : d = m := by simpa using h
        simp [predOf, hcp, hd]
    · simp only [succOf, hcp, ↓reduceIte] at h
      have hm : m ∈ l := succOf_mem l h
      have hcm : c ≠ m := fun e => hc (by rw [e]; exact hm)
      have e : (c :: l).erase p = c :: l.erase p := by
        simp [hcp]
      rw [e]
      simp only [predOf, hcm, hcp, ↓reduceIte]
      exact ih (some c) hl h

theorem succOf_erase_succ [DecidableEq ι] {q p : ι} :
    ∀ l : List ι, l.Nodup → succOf q l = some p → succOf q (l.erase p) = succOf p l := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp [succOf] at h
  | cons c l ih =>
    intro hnd h
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    have hqp : q ≠ p := succOf_ne (c :: l) hnd h
    by_cases hcq : c = q
    · simp only [succOf, hcq, ↓reduceIte] at h
      cases l with
      | nil => simp at h
      | cons d l =>
        have hd : d = p := by simpa using h
        simp [succOf, hcq, hd, hqp]
    · simp only [succOf, hcq, ↓reduceIte] at h
      have hp : p ∈ l := succOf_mem l h
      have hcp : c ≠ p := fun e => hc (by rw [e]; exact hp)
      have e : (c :: l).erase p = c :: l.erase p := by
        simp [hcp]
      rw [e]
      simp only [succOf, hcq, hcp, ↓reduceIte]
      exact ih hl h

theorem sepAux [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {q p m : ι} :
    ∀ (t : List (ι × List α × List α)) (pre g yp : List α) (cl : Bool),
      pre ++ g ++ flat t ∈ C.Can → InvG C pre g yp cl t → (t.map (fun r => r.1)).Nodup →
      succOf q (t.map (fun r => r.1)) = some p → succOf p (t.map (fun r => r.1)) = some m →
      ∀ Pq xq kq yq Sq bq Pm xm km ym Sm bm,
        OccAux C q Pq xq kq yq Sq bq pre (stepAux C p pre g t).1 (stepAux C p pre g t).2 →
        OccAux C m Pm xm km ym Sm bm pre (stepAux C p pre g t).1 (stepAux C p pre g t).2 →
        ∃ M, C.Sep M ∧ Sq = M ++ ((xm ++ km ++ ym) ++ Sm) := by
  intro t
  induction t with
  | nil =>
    intro pre g yp cl _ _ _ h
    simp [succOf] at h
  | cons r t ih =>
    obtain ⟨ℓ, k, G⟩ := r
    intro pre g yp cl hcan hinv hnd hqp hpm Pq xq kq yq Sq bq Pm xm km ym Sm bm hoq hom
    have hqp' : q ≠ p := succOf_ne _ hnd hqp
    have hpm' : p ≠ m := succOf_ne _ hnd hpm
    have hnd' := hnd
    simp only [List.map_cons, List.nodup_cons] at hnd'
    obtain ⟨hℓt, hndt⟩ := hnd'
    simp only [InvG] at hinv
    obtain ⟨xc, yc, cr, hcore, -, -, -, -, hi⟩ := hinv
    have hkne := hC.coreG_ne_nil hcore
    have hcan' : (pre ++ g ++ k) ++ G ++ flat t ∈ C.Can := by
      rw [flat_cons_assoc' pre g k G ℓ t]
      exact hcan
    by_cases hℓ : ℓ = q
    · subst hℓ
      simp only [List.map_cons, succOf, ↓reduceIte] at hqp
      cases t with
      | nil => simp at hqp
      | cons r₁ t₁ =>
        obtain ⟨ℓ₁, kp, Gp⟩ := r₁
        have hℓ₁ : ℓ₁ = p := by simpa using hqp
        subst hℓ₁
        simp only [List.map_cons, succOf, hqp', ↓reduceIte] at hpm
        cases t₁ with
        | nil => simp at hpm
        | cons r₂ t₂ =>
          obtain ⟨ℓ₂, km₀, Gm⟩ := r₂
          have hℓ₂ : ℓ₂ = m := by simpa using hpm
          subst hℓ₂
          have hqm : ℓ ≠ ℓ₂ := by
            intro e
            apply hℓt
            simp [e]
          obtain ⟨H, hH, -, yp', hInvF, hpr⟩ := invG_step_head hC hSle hτS ℓ₁ hcan' hi
            (pp := pre ++ g) (kp := k) (xp := xc) (c := cl.toNat) (fun _ => ⟨rfl, hcore⟩)
          have hne : pre ++ g ++ k ≠ [] := by simp [hkne]
          obtain ⟨hcoreq, -⟩ := hpr hne
          simp only [InvG] at hInvF
          obtain ⟨x, y, cr₂, hcorem, -, hMs, -, -, -⟩ := hInvF
          obtain ⟨M, hHM, hsM⟩ := hMs hne trivial
          have hgap : gapOf C (pre ++ g ++ k) G kp Gp ((ℓ₂, km₀, Gm) :: t₂) = H := by
            unfold gapOf
            rw [hH, drop_take_mid]
          rw [stepAux_tail C hqp', stepAux_head, hgap] at hoq hom
          dsimp only at hoq hom
          rw [occAux_head] at hoq
          rw [occAux_tail C hqm, occAux_head] at hom
          obtain ⟨hPq, hkq, hSq, hMq, hbq, hfq, hkbq⟩ := hoq
          obtain ⟨hPm, hkm, hSm, hMm, hbm, hfm, hkbm⟩ := hom
          subst hkq
          subst hkm
          obtain ⟨-, hyq⟩ := hC.coreG_occ_eq hcoreq hPq hSq hMq hbq hfq hkbq
          obtain ⟨hxm, -⟩ := hC.coreG_occ_eq hcorem hPm hSm hMm hbm hfm hkbm
          refine ⟨M, hsM, ?_⟩
          have h3 : yq ++ Sq = yq ++ (M ++ ((xm ++ km₀ ++ ym) ++ Sm)) := by
            rw [← hSq, hHM, hyq, hxm]
            simp only [flat, List.append_assoc]
            rw [hSm]
          exact List.append_cancel_left h3
    · simp only [List.map_cons, succOf, hℓ, ↓reduceIte] at hqp
      have hp : p ∈ t.map (fun r => r.1) := succOf_mem _ hqp
      have hℓp : ℓ ≠ p := fun e => hℓt (by rw [e]; exact hp)
      simp only [List.map_cons, succOf, hℓp, ↓reduceIte] at hpm
      have hm : m ∈ t.map (fun r => r.1) := succOf_mem _ hpm
      have hℓm : ℓ ≠ m := fun e => hℓt (by rw [e]; exact hm)
      rw [stepAux_tail C hℓp] at hoq hom
      dsimp only at hoq hom
      rw [occAux_tail C hℓ] at hoq
      rw [occAux_tail C hℓm] at hom
      exact ih _ _ _ _ hcan' hi hndt hqp hpm Pq xq kq yq Sq bq Pm xm km ym Sm bm hoq hom

theorem TState.sep_after_step [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {q p m : ι}
    (hqp : succOf q s.labels = some p) (hpm : succOf p s.labels = some m)
    {Pq xq kq yq Sq bq Pm xm km ym Sm bm : List α}
    (hoq : (s.step C p).Occ C q Pq xq kq yq Sq bq)
    (hom : (s.step C p).Occ C m Pm xm km ym Sm bm) :
    ∃ M, C.Sep M ∧ Sq = M ++ ((xm ++ km ++ ym) ++ Sm) := by
  obtain ⟨hw, yp, cl, hi⟩ := hs
  have hcan : [] ++ s.head ++ flat s.tail ∈ C.Can := by simpa [TState.word] using hw
  exact sepAux hC hSle hτS s.tail [] s.head yp cl hcan hi hnd hqp hpm _ _ _ _ _ _ _ _ _ _ _ _ hoq hom

theorem TState.iso_right_of_sep [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {q m : ι}
    (hqm : succOf q s.labels = some m) {Pq xq kq yq Sq bq Pm xm km ym Sm bm M : List α}
    (hoq : s.Occ C q Pq xq kq yq Sq bq) (hom : s.Occ C m Pm xm km ym Sm bm)
    (hsep : C.Sep M) (hS : Sq = M ++ ((xm ++ km ++ ym) ++ Sm))
    {P' x' k' y' S' b' : List α} (h' : (s.step C q).Occ C m P' x' k' y' S' b') : x' = xm := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, -, -, T, -⟩ :=
    TState.turn_data hC hτS hs hoq
  rw [hS] at T
  obtain ⟨w, bw, hbw, hw, hwM, hwl⟩ := hsep
  obtain ⟨M', hM'ne, hME, hR'⟩ := hC.isolated_right T hbw hw hwM hwl
  obtain ⟨hMm, -, -, -⟩ := occAux_data _ _ _ hom
  have hPm : Pm = (Pq ++ (xq ++ kq ++ yq) ++ E₂) ++ M' := by
    have h1 := (TState.occ_word hom).symm.trans (TState.occ_word hoq)
    rw [hS, hME] at h1
    have h2 : Pm ++ ((xm ++ km ++ ym) ++ Sm) =
        ((Pq ++ (xq ++ kq ++ yq) ++ E₂) ++ M') ++ ((xm ++ km ++ ym) ++ Sm) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_right h2
  rw [hPm] at hMm
  have hMm' : C.MaxOcc ((L' ++ D₃ ++ v' ++ E₃) ++ M') (xm ++ km ++ ym) Sm :=
    hMm.change_left hM'ne
  have hword : (s.step C q).word =
      ((L' ++ D₃ ++ v' ++ E₃) ++ M') ++ (xm ++ km ++ ym) ++ Sm := by
    rw [TState.step_word_of_occ hC hS1 hSle hτS s hs hoq ha hv, hS, T.hres, hR']
    simp [List.append_assoc]
  obtain ⟨hk', hyS⟩ := occAux_step_succ s.tail [] s.head hnd hqm hom h'
  rw [hk'] at h'
  obtain ⟨hM', hb', hfb', hkb'⟩ := occAux_data _ _ _ h'
  have hP : P' ++ x' = ((L' ++ D₃ ++ v' ++ E₃) ++ M') ++ xm := by
    have h4 := (TState.occ_word h').symm.trans hword
    have h5 : (P' ++ x') ++ (km ++ (y' ++ S')) =
        (((L' ++ D₃ ++ v' ++ E₃) ++ M') ++ xm) ++ (km ++ (ym ++ Sm)) := by
      simpa [List.append_assoc] using h4
    rw [hyS] at h5
    exact List.append_cancel_right h5
  exact (hC.maxOcc_unique hM' hMm' hP hyS hb' (RankCtx.fracPower_core hfb') hkb').1

theorem TState.iso_left_of_sep [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {q m : ι}
    (hqm : succOf q s.labels = some m) {Pq xq kq yq Sq bq Pm xm km ym Sm bm M : List α}
    (hoq : s.Occ C q Pq xq kq yq Sq bq) (hom : s.Occ C m Pm xm km ym Sm bm)
    (hsep : C.Sep M) (hS : Sq = M ++ ((xm ++ km ++ ym) ++ Sm))
    {P' x' k' y' S' b' : List α} (h' : (s.step C m).Occ C q P' x' k' y' S' b') : y' = yq := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, -, -, T, -⟩ :=
    TState.turn_data hC hτS hs hom
  have hPm : Pm = (Pq ++ (xq ++ kq ++ yq)) ++ M := by
    have h1 := (TState.occ_word hom).symm.trans (TState.occ_word hoq)
    rw [hS] at h1
    have h2 : Pm ++ ((xm ++ km ++ ym) ++ Sm) =
        ((Pq ++ (xq ++ kq ++ yq)) ++ M) ++ ((xm ++ km ++ ym) ++ Sm) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_right h2
  rw [hPm] at T
  obtain ⟨w, bw, hbw, hw, hwM, hwl⟩ := hsep
  obtain ⟨M', hM'ne, hMD, hL'⟩ := hC.isolated_left T hbw hw hwM hwl
  obtain ⟨hMq, -, -, -⟩ := occAux_data _ _ _ hoq
  have hSq : Sq = M' ++ (D₁ ++ ((xm ++ km ++ ym) ++ Sm)) := by
    rw [hS, hMD]
    simp [List.append_assoc]
  rw [hSq] at hMq
  have hMq' : C.MaxOcc Pq (xq ++ kq ++ yq) (M' ++ (D₃ ++ v' ++ E₃ ++ R')) :=
    hMq.change_right hM'ne
  have hword : (s.step C m).word =
      Pq ++ (xq ++ kq ++ yq) ++ (M' ++ (D₃ ++ v' ++ E₃ ++ R')) := by
    rw [TState.step_word_of_occ hC hS1 hSle hτS s hs hom ha hv, hPm, T.hres, hL']
    simp [List.append_assoc]
  obtain ⟨hk', hPx⟩ := occAux_step_pred s.tail [] s.head hnd hqm hoq h'
  rw [hk'] at h'
  obtain ⟨hM', hb', hfb', hkb'⟩ := occAux_data _ _ _ h'
  have hyS : y' ++ S' = yq ++ (M' ++ (D₃ ++ v' ++ E₃ ++ R')) := by
    have h4 := (TState.occ_word h').symm.trans hword
    have h5 : ((P' ++ x') ++ kq) ++ (y' ++ S') =
        ((Pq ++ xq) ++ kq) ++ (yq ++ (M' ++ (D₃ ++ v' ++ E₃ ++ R'))) := by
      simpa [List.append_assoc] using h4
    rw [hPx] at h5
    exact List.append_cancel_left h5
  exact (hC.maxOcc_unique hM' hMq' hPx hyS hb' (RankCtx.fracPower_core hfb') hkb').2

theorem TState.mem_labels_step [DecidableEq ι] (C : RankCtx α) {s : TState ι α} {a ℓ : ι}
    (ha : a ∈ s.labels) (hne : a ≠ ℓ) : a ∈ (s.step C ℓ).labels := by
  rw [TState.labels_step]
  exact (List.mem_erase_of_ne hne).mpr ha

theorem TState.step_comm_of_invG [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) {a b : ι} (hab : a ≠ b) :
    (s.step C a).step C b = (s.step C b).step C a :=
  TState.run_perm_of_invG hC hS1 hSle hτS (List.Perm.swap b a []) (by simp [hab]) s hs

theorem TState.frozen_left_two [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {q p m : ι}
    (hqp : succOf q s.labels = some p) (hpm : succOf p s.labels = some m)
    {P x k y S b : List α} (h₁ : (s.step C p).Occ C m P x k y S b)
    {P' x' k' y' S' b' : List α} (h₂ : ((s.step C p).step C q).Occ C m P' x' k' y' S' b') :
    x' = x := by
  have hqp' : q ≠ p := succOf_ne s.labels hnd hqp
  have hs₁ := TState.invG_step hC hS1 hSle hτS p s hs
  have hnd₁ : (s.step C p).labels.Nodup := by
    rw [TState.labels_step]
    exact hnd.erase p
  have hqm : succOf q (s.step C p).labels = some m := by
    rw [TState.labels_step, succOf_erase_succ s.labels hnd hqp, hpm]
  have hq₁ : q ∈ (s.step C p).labels :=
    TState.mem_labels_step C (succOf_mem_self _ hqp) hqp'
  obtain ⟨Pq, xq, kq, yq, Sq, bq, hoq⟩ := TState.occ_exists hs₁ hq₁
  obtain ⟨M, hsM, hS⟩ := TState.sep_after_step hC hSle hτS hs hnd hqp hpm hoq h₁
  exact TState.iso_right_of_sep hC hS1 hSle hτS hs₁ hnd₁ hqm hoq h₁ hsM hS h₂

theorem TState.frozen_right_two [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {q p m : ι}
    (hqp : succOf q s.labels = some p) (hpm : succOf p s.labels = some m)
    {P x k y S b : List α} (h₁ : (s.step C p).Occ C q P x k y S b)
    {P' x' k' y' S' b' : List α} (h₂ : ((s.step C p).step C m).Occ C q P' x' k' y' S' b') :
    y' = y := by
  have hpm' : p ≠ m := succOf_ne s.labels hnd hpm
  have hs₁ := TState.invG_step hC hS1 hSle hτS p s hs
  have hnd₁ : (s.step C p).labels.Nodup := by
    rw [TState.labels_step]
    exact hnd.erase p
  have hqm : succOf q (s.step C p).labels = some m := by
    rw [TState.labels_step, succOf_erase_succ s.labels hnd hqp, hpm]
  have hm₁ : m ∈ (s.step C p).labels :=
    TState.mem_labels_step C (succOf_mem _ hpm) (Ne.symm hpm')
  obtain ⟨Pm, xm, km, ym, Sm, bm, hom⟩ := TState.occ_exists hs₁ hm₁
  obtain ⟨M, hsM, hS⟩ := TState.sep_after_step hC hSle hτS hs hnd hqp hpm h₁ hom
  exact TState.iso_left_of_sep hC hS1 hSle hτS hs₁ hnd₁ hqm h₁ hom hsM hS h₂

theorem TState.frozen_left_aux [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {m : ι} :
    ∀ (N : ℕ) (σ : List ι), σ.length ≤ N → σ.Nodup → m ∉ σ →
      ∀ (s : TState ι α), s.InvG C → s.labels.Nodup → ∀ p : ι, succOf p s.labels = some m →
      ∀ {P x k y S b : List α}, (s.step C p).Occ C m P x k y S b →
      ∀ {P' x' k' y' S' b' : List α}, ((s.step C p).run C σ).Occ C m P' x' k' y' S' b' →
      x'.length = x.length := by
  intro N
  induction N with
  | zero =>
    intro σ hN _ _ s hs _ p _ P x k y S b h P' x' k' y' S' b' h'
    have hσ0 : σ = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hσ0] at h'
    have h'' : (s.step C p).Occ C m P' x' k' y' S' b' := h'
    obtain ⟨-, hx, -⟩ := TState.occ_unique hC h h''
    rw [hx]
  | succ N ih =>
    intro σ hN hσ hmσ s hs hnd p hpm P x k y S b h P' x' k' y' S' b' h'
    have hpm' : p ≠ m := succOf_ne s.labels hnd hpm
    have hs₁ := TState.invG_step hC hS1 hSle hτS p s hs
    by_cases hq : ∃ q ∈ σ, predOf p none s.labels = some q
    · obtain ⟨q, hqσ, hpred⟩ := hq
      have hqp : succOf q s.labels = some p := succOf_of_predOf hnd hpred
      have hqp' : q ≠ p := succOf_ne s.labels hnd hqp
      have hqm : q ≠ m := fun e => hmσ (by rw [← e]; exact hqσ)
      have e1 := TState.run_perm_of_invG hC hS1 hSle hτS (List.perm_cons_erase hqσ) hσ (s.step C p) hs₁
      have e2 : (s.step C p).run C (q :: σ.erase q) =
          ((s.step C p).step C q).run C (σ.erase q) := rfl
      have e3 := TState.step_comm_of_invG hC hS1 hSle hτS hs (Ne.symm hqp')
      rw [e1, e2, e3] at h'
      have hm₁ : m ∈ ((s.step C p).step C q).labels :=
        TState.mem_labels_step C (TState.mem_labels_step C (succOf_mem _ hpm) (Ne.symm hpm'))
          (Ne.symm hqm)
      obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, h₂⟩ :=
        TState.occ_exists (TState.invG_step hC hS1 hSle hτS q _ hs₁) hm₁
      have hx₂ : x₂ = x := TState.frozen_left_two hC hS1 hSle hτS hs hnd hqp hpm h h₂
      rw [e3] at h₂
      have hs' := TState.invG_step hC hS1 hSle hτS q s hs
      have hnd' : (s.step C q).labels.Nodup := by
        rw [TState.labels_step]
        exact hnd.erase q
      have hpm₂ : succOf p (s.step C q).labels = some m := by
        rw [TState.labels_step,
          succOf_erase hqp' _ (by rw [hpm]; intro e; exact hqm (Option.some.inj e).symm), hpm]
      have hlen : (σ.erase q).length ≤ N := by
        rw [List.length_erase_of_mem hqσ]
        omega
      have h3 := ih (σ.erase q) hlen (hσ.erase q) (fun hm => hmσ (List.mem_of_mem_erase hm))
        (s.step C q) hs' hnd' p hpm₂ h₂ h'
      rw [h3, hx₂]
    · have hall : ∀ ℓ ∈ σ, predOf m none (s.step C p).labels ≠ some ℓ := by
        intro ℓ hℓ he
        rw [TState.labels_step, predOf_erase_pred s.labels none hnd hpm] at he
        exact hq ⟨ℓ, hℓ, he⟩
      obtain ⟨P₂, x₂, y₂, S₂, b₂, h₂, -, -, -, hx₂, -⟩ :=
        TState.occ_run hC hS1 hSle hτS hσ hmσ (s.step C p) hs₁ h
      obtain ⟨-, hx, -⟩ := TState.occ_unique hC h₂ h'
      rw [← hx, hx₂ hall]

theorem TState.frozen_left [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {p m : ι}
    (hpm : succOf p s.labels = some m) {σ : List ι} (hσ : σ.Nodup) (hmσ : m ∉ σ)
    {P x k y S b : List α} (h : (s.step C p).Occ C m P x k y S b)
    {P' x' k' y' S' b' : List α} (h' : ((s.step C p).run C σ).Occ C m P' x' k' y' S' b') :
    x'.length = x.length :=
  TState.frozen_left_aux hC hS1 hSle hτS σ.length σ (Nat.le_refl _) hσ hmσ s hs hnd p hpm h h'

theorem TState.frozen_right_aux [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {q : ι} :
    ∀ (N : ℕ) (σ : List ι), σ.length ≤ N → σ.Nodup → q ∉ σ →
      ∀ (s : TState ι α), s.InvG C → s.labels.Nodup → ∀ p : ι, succOf q s.labels = some p →
      ∀ {P x k y S b : List α}, (s.step C p).Occ C q P x k y S b →
      ∀ {P' x' k' y' S' b' : List α}, ((s.step C p).run C σ).Occ C q P' x' k' y' S' b' →
      y'.length = y.length := by
  intro N
  induction N with
  | zero =>
    intro σ hN _ _ s hs _ p _ P x k y S b h P' x' k' y' S' b' h'
    have hσ0 : σ = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hσ0] at h'
    have h'' : (s.step C p).Occ C q P' x' k' y' S' b' := h'
    obtain ⟨-, -, -, hy, -⟩ := TState.occ_unique hC h h''
    rw [hy]
  | succ N ih =>
    intro σ hN hσ hqσ s hs hnd p hqp P x k y S b h P' x' k' y' S' b' h'
    have hqp' : q ≠ p := succOf_ne s.labels hnd hqp
    have hs₁ := TState.invG_step hC hS1 hSle hτS p s hs
    by_cases hm : ∃ m ∈ σ, succOf p s.labels = some m
    · obtain ⟨m, hmσ, hpm⟩ := hm
      have hpm' : p ≠ m := succOf_ne s.labels hnd hpm
      have hqm : q ≠ m := fun e => hqσ (by rw [e]; exact hmσ)
      have e1 := TState.run_perm_of_invG hC hS1 hSle hτS (List.perm_cons_erase hmσ) hσ (s.step C p) hs₁
      have e2 : (s.step C p).run C (m :: σ.erase m) =
          ((s.step C p).step C m).run C (σ.erase m) := rfl
      have e3 := TState.step_comm_of_invG hC hS1 hSle hτS hs hpm'
      rw [e1, e2, e3] at h'
      have hq₁ : q ∈ ((s.step C p).step C m).labels :=
        TState.mem_labels_step C (TState.mem_labels_step C (succOf_mem_self _ hqp) hqp') hqm
      obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, h₂⟩ :=
        TState.occ_exists (TState.invG_step hC hS1 hSle hτS m _ hs₁) hq₁
      have hy₂ : y₂ = y := TState.frozen_right_two hC hS1 hSle hτS hs hnd hqp hpm h h₂
      rw [e3] at h₂
      have hs' := TState.invG_step hC hS1 hSle hτS m s hs
      have hnd' : (s.step C m).labels.Nodup := by
        rw [TState.labels_step]
        exact hnd.erase m
      have hqp₂ : succOf q (s.step C m).labels = some p := by
        rw [TState.labels_step,
          succOf_erase (Ne.symm hqm) _ (by rw [hqp]; intro e; exact hpm' (Option.some.inj e)),
          hqp]
      have hlen : (σ.erase m).length ≤ N := by
        rw [List.length_erase_of_mem hmσ]
        omega
      have h3 := ih (σ.erase m) hlen (hσ.erase m) (fun hq => hqσ (List.mem_of_mem_erase hq))
        (s.step C m) hs' hnd' p hqp₂ h₂ h'
      rw [h3, hy₂]
    · have hall : ∀ ℓ ∈ σ, succOf q (s.step C p).labels ≠ some ℓ := by
        intro ℓ hℓ he
        rw [TState.labels_step, succOf_erase_succ s.labels hnd hqp] at he
        exact hm ⟨ℓ, hℓ, he⟩
      obtain ⟨P₂, x₂, y₂, S₂, b₂, h₂, -, -, -, -, hy₂⟩ :=
        TState.occ_run hC hS1 hSle hτS hσ hqσ (s.step C p) hs₁ h
      obtain ⟨-, -, -, hy, -⟩ := TState.occ_unique hC h₂ h'
      rw [← hy, hy₂ hall]

theorem TState.frozen_right [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {q p : ι}
    (hqp : succOf q s.labels = some p) {σ : List ι} (hσ : σ.Nodup) (hqσ : q ∉ σ)
    {P x k y S b : List α} (h : (s.step C p).Occ C q P x k y S b)
    {P' x' k' y' S' b' : List α} (h' : ((s.step C p).run C σ).Occ C q P' x' k' y' S' b') :
    y'.length = y.length :=
  TState.frozen_right_aux hC hS1 hSle hτS σ.length σ (Nat.le_refl _) hσ hqσ s hs hnd p hqp h h'

theorem TState.occ_run_two [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {m : ι} {σ γ : List ι}
    (hσ : σ.Nodup) (hγ : γ.Nodup) (hmσ : m ∉ σ) (hmγ : m ∉ γ)
    {P x k y S b : List α} (h : s.Occ C m P x k y S b)
    {P₁ x₁ k₁ y₁ S₁ b₁ : List α} (h₁ : (s.run C σ).Occ C m P₁ x₁ k₁ y₁ S₁ b₁)
    {P₂ x₂ k₂ y₂ S₂ b₂ : List α} (h₂ : (s.run C γ).Occ C m P₂ x₂ k₂ y₂ S₂ b₂) :
    k₁ = k ∧ k₂ = k ∧ b₁.length = b.length ∧ b₂.length = b.length ∧
      Near C b x₁.length x₂.length ∧ Near C b y₁.length y₂.length := by
  have hbr := occAux_root _ _ _ h
  obtain ⟨Pa, xa, ya, Sa, ba, ha, hba, ⟨hxa1, hxa2⟩, ⟨hya1, hya2⟩, hxa, hya⟩ :=
    TState.occ_run hC hS1 hSle hτS hσ hmσ s hs h
  obtain ⟨Pc, xc, yc, Sc, bc, hc, hbc, ⟨hxc1, hxc2⟩, ⟨hyc1, hyc2⟩, hxc, hyc⟩ :=
    TState.occ_run hC hS1 hSle hτS hγ hmγ s hs h
  obtain ⟨-, hx₁, hk₁, hy₁, -, hb₁⟩ := TState.occ_unique hC ha h₁
  obtain ⟨-, hx₂, hk₂, hy₂, -, hb₂⟩ := TState.occ_unique hC hc h₂
  rw [← hx₁, ← hy₁, ← hx₂, ← hy₂]
  refine ⟨hk₁.symm, hk₂.symm, by rw [hb₁, hba], by rw [hb₂, hbc], ?_, ?_⟩
  ·
    by_cases hp : ∃ p ∈ σ, predOf m none s.labels = some p
    · by_cases hp' : ∃ p ∈ γ, predOf m none s.labels = some p
      · obtain ⟨p, hpσ, hpred⟩ := hp
        obtain ⟨p', hpγ, hpred'⟩ := hp'
        have hpp : p' = p := Option.some.inj (hpred'.symm.trans hpred)
        rw [hpp] at hpγ
        have hpm : succOf p s.labels = some m := succOf_of_predOf hnd hpred
        have hpm' : p ≠ m := succOf_ne s.labels hnd hpm
        have hs₁ := TState.invG_step hC hS1 hSle hτS p s hs
        have hm₁ : m ∈ (s.step C p).labels :=
          TState.mem_labels_step C (succOf_mem _ hpm) (Ne.symm hpm')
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
        exact hC.near_refl hbr _
      · have hx := hxc (fun ℓ hℓ he => hp' ⟨ℓ, hℓ, he⟩)
        rw [hx]
        exact ⟨hxa2, hxa1⟩
    · have hx := hxa (fun ℓ hℓ he => hp ⟨ℓ, hℓ, he⟩)
      rw [hx]
      exact ⟨hxc1, hxc2⟩
  ·
    by_cases hp : ∃ p ∈ σ, succOf m s.labels = some p
    · by_cases hp' : ∃ p ∈ γ, succOf m s.labels = some p
      · obtain ⟨p, hpσ, hsucc⟩ := hp
        obtain ⟨p', hpγ, hsucc'⟩ := hp'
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
        exact hC.near_refl hbr _
      · have hy := hyc (fun ℓ hℓ he => hp' ⟨ℓ, hℓ, he⟩)
        rw [hy]
        exact ⟨hya2, hya1⟩
    · have hy := hya (fun ℓ hℓ he => hp ⟨ℓ, hℓ, he⟩)
      rw [hy]
      exact ⟨hyc1, hyc2⟩

end BurnsideOdd
