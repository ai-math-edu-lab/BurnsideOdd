import BurnsideOdd.Sp12VGap
import BurnsideOdd.Sp12YVerdict

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12V

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12D Sp12X Sp12Y Sp12Z Sp12R L510 Low

variable {m n : ℕ}

section Sides

open Thin

variable {α ι : Type*} {C : RankCtx α}

theorem side_dir_w (K : TC.Std C) (hSτ : C.S ≤ C.τ) {s t : TState ℕ α}
    (hs : s.InvG C) (hnd : s.labels.Nodup) (ht : t.InvG C) (hndt : t.labels.Nodup)
    (hBs : s.Bounded C) (hBt : t.Bounded C) {D : ℕ → Prop} {Z : List α}
    (h : PSim C s t D Z) {W : List ℕ}
    (hWD : ∀ c ∈ W, D c) {ℓ : ℕ} (hℓ : ℓ ∈ W) (hbef : ∀ c ∈ W, c ≠ ℓ → Before c ℓ s.labels)
    {ρ : List ℕ} (nρ : ρ.Nodup) (hρ : ∀ c ∈ ρ, c ∈ W) {i : ℕ} (hi : i ∈ W)
    (hiℓ' : i = ℓ → ℓ ∉ ρ) {z : List α} {B : ℕ} (hz : s.Side C ρ i z B) : t.Side C ρ i z B := by
  have hρD : ∀ c ∈ ρ, D c := fun c hc => hWD c (hρ c hc)
  by_cases hℓρ : ℓ ∈ ρ
  · have hiℓ : i ≠ ℓ := fun e => hiℓ' e hℓρ
    exact side_transfer_last K hSτ hs hnd ht hndt hBs hBt h nρ hρD hℓρ
      (fun b hb hbne => hbef b (hρ b hb) hbne) (hWD i hi) (hbef i hi hiℓ) hz
  · by_cases hiℓ : i = ℓ
    · subst hiℓ
      exact side_transfer_unturned K hs hnd ht hndt h nρ hρD
        (fun c hc => ⟨i, hWD i hℓ, hℓρ, hbef c (hρ c hc) (fun e => hℓρ (e ▸ hc))⟩)
        (hWD i hℓ) hℓρ hz
    · exact L510.side_transfer K hs hnd ht hndt hBs hBt h nρ hρD (hWD ℓ hℓ) hℓρ
        (fun c hc => hbef c (hρ c hc) (fun e => hℓρ (e ▸ hc))) (hWD i hi) (hbef i hi hiℓ) hz

end Sides

theorem prefix_sides_w (s : Final5.Stage3 m n 12 1) (hn : 449 ≤ n) {X R R' : Wd m}
    (H : (ctxR s.val).WordHyp 63 (X ++ R)) (H' : (ctxR s.val).WordHyp 63 (X ++ R'))
    {W T₁ T₂ : List ℕ}
    (e₁ : (TState.ofWord (ctxR s.val) 63 (X ++ R)).labels = W ++ T₁)
    (e₂ : (TState.ofWord (ctxR s.val) 63 (X ++ R')).labels = W ++ T₂)
    (en : ∀ i ∈ W, EndIn (ctxR s.val) 63 (X ++ R) X i)
    {z : ℕ} (zW : z ∈ W) (zmax : ∀ i ∈ W, i ≤ z) :
    ∀ ρ : List ℕ, ρ.Nodup → (∀ c ∈ ρ, c ∈ W) → ∀ i ∈ W, (i = z → z ∉ ρ) → ∀ (w : Wd m) (B : ℕ),
      ((TState.ofWord (ctxR s.val) 63 (X ++ R)).sys (ctxR s.val)).Side ρ i w B ↔
        ((TState.ofWord (ctxR s.val) 63 (X ++ R')).sys (ctxR s.val)).Side ρ i w B := by
  classical
  have K : TC.Std (ctxR s.val) := ctxR_std s.val (by omega) (by omega)
  have hSτ : (ctxR s.val).S ≤ (ctxR s.val).τ := by rw [ctxR_S, ctxR_τ]
  have sim := psim_ofWord K.ax H H'
  have sim' := psim_ofWord K.ax H' H
  have D₁ : ∀ i ∈ W, InX (ctxR s.val) 63 (X ++ R) X i := fun i hi => inX_of_endIn K.ax H (en i hi)
  have D₂ : ∀ i ∈ W, InX (ctxR s.val) 63 (X ++ R') X i := fun i hi =>
    inX_of_endIn K.ax H' (en i hi).transfer
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have bef {J : Wd m} {tail : List ℕ}
      (ord : (TState.ofWord (ctxR s.val) 63 (X ++ J)).labels.Pairwise (· < ·))
      (l : (TState.ofWord (ctxR s.val) 63 (X ++ J)).labels = W ++ tail) (i) (hi : i ∈ W)
      (ne : i ≠ z) : Before i z (TState.ofWord (ctxR s.val) 63 (X ++ J)).labels :=
    (before_iff_lt _ ord (l ▸ List.mem_append_left _ hi) (l ▸ List.mem_append_left _ zW)).mpr
      (lt_of_le_of_ne (zmax i hi) ne)
  intro ρ nd sub i hi hiz w B
  constructor
  · exact side_dir_w K hSτ (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H)
      (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H') (TState.ofWord_bounded K.ax H)
      (TState.ofWord_bounded K.ax H') sim D₁ zW (bef ord₁ e₁) nd sub hi hiz
  · exact side_dir_w K hSτ (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H')
      (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H) (TState.ofWord_bounded K.ax H')
      (TState.ofWord_bounded K.ax H) sim' D₂ zW (bef ord₂ e₂) nd sub hi hiz

theorem fixed_candidate {α : Type*} {Y₁ Y₂ : SideSys ℕ α} {W T₁ T₂ : List ℕ} {lam idx : ℕ → ℕ}
    (e₁ : Y₁.labels = W ++ T₁) (e₂ : Y₂.labels = W ++ T₂) (ax₁ : Y₁.Ax) (ax₂ : Y₂.Ax)
    (ord₁ : Y₁.labels.Pairwise (· < ·)) (ord₂ : Y₂.labels.Pairwise (· < ·))
    {z : ℕ} (zW : z ∈ W) (zmax : ∀ i ∈ W, i ≤ z) {v : Bool → Bool}
    (fix₁ : OwnVerdict Y₁ lam z v) (fix₂ : OwnVerdict Y₂ lam z v)
    (hs : ∀ ρ : List ℕ, ρ.Nodup → (∀ c ∈ ρ, c ∈ W) → ∀ i ∈ W, i ≠ z → ∀ (w : List α) (B : ℕ),
      Y₁.Side ρ i w B ↔ Y₂.Side ρ i w B)
    {a : ℕ} (aW : a ∈ W) (az : a ≠ z)
    (hfull : succOf a Y₁.labels = some z → SideEqOn Y₁ Y₂ (· ∈ W))
    {kind : Bool} {seq σ : List ℕ} (c : Y₁.Cand lam idx kind seq σ) (h0 : seq[0]? = some a) :
    Y₂.Cand lam idx kind seq σ := by
  classical
  have nd₁ := ax₁.nodup
  have inW : ∀ {Y : SideSys ℕ α} {T : List ℕ}, Y.labels = W ++ T → Y.labels.Pairwise (· < ·) →
      ∀ t ∈ Y.labels, t ≤ z → t ∈ W := by
    intro Y T e o t ht htz
    rw [e] at ht o
    rcases List.mem_append.mp ht with h | h
    · exact h
    · have := (List.pairwise_append.mp o).2.2 z zW t h
      omega
  have zl₁ : z ∈ Y₁.labels := by rw [e₁]; exact List.mem_append_left _ zW
  have zl₂ : z ∈ Y₂.labels := by rw [e₂]; exact List.mem_append_left _ zW
  have zlast : ∀ p, seq[p]? = some z → seq.length = p + 1 := by
    intro p hp
    have p1 : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with rfl | h
      · rw [h0] at hp
        exact absurd (Option.some.inj hp) az
      · exact h
    exact fixed_site_stops ax₁ fix₁ c hp p1
  have bound : ∀ p (hp : p < seq.length), seq[p] ∈ W := by
    intro p
    induction p with
    | zero =>
      intro hp
      rw [List.getElem?_eq_getElem hp, Option.some.injEq] at h0
      rw [h0]
      exact aW
    | succ p ih =>
      intro hp
      have prev := ih (by omega)
      have get₀ := List.getElem?_eq_getElem (show p < seq.length by omega)
      have get₁ := List.getElem?_eq_getElem hp
      have next := succOf_of_infix c.common.consecutive nd₁ get₀ get₁
      have pz : seq[p] ≠ z := by
        intro e
        rw [e] at get₀
        have := zlast p get₀
        omega
      have plt : seq[p] < z := lt_of_le_of_ne (zmax _ prev) pz
      obtain ⟨-, between⟩ := CertM.succOf_lt_le _ ord₁ next
      exact inW e₁ ord₁ _ (succOf_mem _ next) (between z zl₁ plt)
  have allIn : ∀ x ∈ seq, x ∈ W := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact bound j hj
  have hcons : seq <:+: W := by
    have ci := c.common.consecutive
    rw [e₁] at ci
    obtain ⟨u, v', e, hu, hv⟩ := Sp12C.infix_append_split ci
    have nd := nd₁
    rw [e₁] at nd
    have nv : v' = [] := by
      cases v' with
      | nil => rfl
      | cons x xs =>
        exfalso
        have xt := hv.subset (List.mem_cons_self ..)
        have xw := allIn x (by rw [e]; simp)
        exact List.disjoint_of_nodup_append nd xw xt
    simpa only [e, nv, List.append_nil] using (show u <:+: W from hu)
  have hσW : ∀ x ∈ σ, x ∈ W := fun x hx => allIn x (c.common.sub x hx)
  have nσ := c.common.nodup
  have gm : ∀ {p : ℕ} {x : ℕ}, seq[p]? = some x → x ∈ W :=
    fun hx => allIn _ (List.mem_of_getElem? hx)
  have tr : ∀ {ρ : List ℕ}, ρ.Nodup → (∀ c ∈ ρ, c ∈ W) → ∀ {i : ℕ}, i ∈ W → i ≠ z →
      ∀ {w : List α} {B : ℕ}, Y₁.Side ρ i w B → Y₂.Side ρ i w B :=
    fun {_} nρ hρ {_} hi hiz {_ _} s => (hs _ nρ hρ _ hi hiz _ _).mp s
  have second : ∀ a₁, seq[1]? = some a₁ → a₁ = z → SideEqOn Y₁ Y₂ (· ∈ W) := by
    intro a₁ h1 e
    apply hfull
    rw [← e]
    exact succOf_of_infix c.common.consecutive nd₁ h0 h1
  have notz : ∀ p x, seq[p]? = some x → p + 1 < seq.length → x ≠ z := by
    intro p x hx hp e
    rw [e] at hx
    have := zlast p hx
    omega
  have cm : Y₂.CertCommon lam idx seq σ := by
    refine ⟨?_, c.common.two, c.common.sub, nσ, ?_, ?_, ?_⟩
    · rw [e₂]
      exact hcons.trans (List.prefix_append W T₂).isInfix
    · intro a₀ a₁ h0' h1'
      obtain ⟨ρ, nρ, sρ, hc⟩ := c.common.c1 a₀ a₁ h0' h1'
      have hρ : ∀ x ∈ ρ, x ∈ W := fun x hx => by
        rcases sρ x hx with rfl | rfl
        · exact gm h0'
        · exact gm h1'
      have a₀z : a₀ ≠ z := by
        rw [h0] at h0'
        rw [← Option.some.inj h0']
        exact az
      refine ⟨ρ, nρ, sρ, ?_⟩
      by_cases a₁z : a₁ = z
      · have full := second a₁ h1' a₁z
        rcases hc with ⟨w, w', B, B', s1, s2, s3⟩ | ⟨w, w', B, B', s1, s2, s3⟩
        · exact Or.inl ⟨w, w', B, B', (full ρ nρ hρ _ (gm h1') _ _).mp s1,
            (full _ (toggle_nodup nρ) (toggle_sub (gm h0') hρ) _ (gm h1') _ _).mp s2, s3⟩
        · exact Or.inr ⟨w, w', B, B', (full ρ nρ hρ _ (gm h0') _ _).mp s1,
            (full _ (toggle_nodup nρ) (toggle_sub (gm h1') hρ) _ (gm h0') _ _).mp s2, s3⟩
      · rcases hc with ⟨w, w', B, B', s1, s2, s3⟩ | ⟨w, w', B, B', s1, s2, s3⟩
        · exact Or.inl ⟨w, w', B, B', tr nρ hρ (gm h1') a₁z s1,
            tr (toggle_nodup nρ) (toggle_sub (gm h0') hρ) (gm h1') a₁z s2, s3⟩
        · exact Or.inr ⟨w, w', B, B', tr nρ hρ (gm h0') a₀z s1,
            tr (toggle_nodup nρ) (toggle_sub (gm h1') hρ) (gm h0') a₀z s2, s3⟩
    · intro a₀ a₁ h0' h1'
      obtain ⟨w, w', B, B', s1, s2, l1, l2⟩ := c.common.c3 a₀ a₁ h0' h1'
      by_cases a₁z : a₁ = z
      · have full := second a₁ h1' a₁z
        exact ⟨w, w', B, B', (full σ nσ hσW _ (gm h1') _ _).mp s1,
          (full _ (toggle_nodup nσ) (toggle_sub (gm h0') hσW) _ (gm h1') _ _).mp s2, l1, l2⟩
      · exact ⟨w, w', B, B', tr nσ hσW (gm h1') a₁z s1,
          tr (toggle_nodup nσ) (toggle_sub (gm h0') hσW) (gm h1') a₁z s2, l1, l2⟩
    · intro p a' a'' hp h1' h2'
      obtain ⟨w, B, s, l⟩ := c.common.c4 p a' a'' hp h1' h2'
      have hlen := lt_of_getElem? h1'
      exact ⟨w, B, tr (toggle_nodup nσ) (toggle_sub (gm h1') hσW) (gm h2')
        (notz _ _ h2' (by omega)) s, l⟩
  have internal : ∀ p b, 1 ≤ p → p + 1 < seq.length → seq[p]? = some b →
      ∃ w B, Y₂.Side σ b w B ∧ 2 * w.length ≤ lam (idx p) * B := by
    intro p b h1' h2' h3'
    obtain ⟨w, B, s, l⟩ := c.c2 p b h1' h2' h3'
    exact ⟨w, B, tr nσ hσW (gm h3') (notz _ _ h3' h2') s, l⟩
  have cfg₁ : Y₁.Cfg σ := ⟨nσ, fun j hj => c.common.consecutive.subset (c.common.sub j hj)⟩
  cases hl : seq.getLast? with
  | none =>
    exfalso
    have e := List.getLast?_eq_none_iff.mp hl
    have := c.common.two
    rw [e] at this
    simp at this
  | some a' =>
    by_cases a'z : a' = z
    · rw [a'z] at hl
      obtain ⟨w, B, s, l⟩ := c.last z hl
      have fv := fix₁ σ cfg₁ w B s (idx (seq.length - 1))
      have hk : kind = v (decide (z ∈ σ)) := by
        generalize v (decide (z ∈ σ)) = b at fv ⊢
        cases kind <;> cases b <;> first | rfl | (exfalso; simp only [Cmp] at l fv; omega)
      rw [hk]
      exact finish_fixed_site ax₂ ord₂ fix₂ cm hl internal
    · have aV : a' ∈ W := allIn _ (List.mem_of_getLast? hl)
      refine ⟨cm, internal, ?_, ?_⟩
      · intro b hb
        have eb : b = a' := Option.some.inj (hb.symm.trans hl)
        rw [eb]
        obtain ⟨w, B, s, l⟩ := c.last a' hl
        exact ⟨w, B, tr nσ hσW aV a'z s, l⟩
      · intro b ℓ hb hr
        have eb : b = a' := Option.some.inj (hb.symm.trans hl)
        rw [eb] at hr ⊢
        have am : a' ∈ Y₂.labels := by rw [e₂]; exact List.mem_append_left _ aV
        obtain ⟨ab, bm⟩ := rightOf_lt ord₂ hr
        have a'lt : a' < z := lt_of_le_of_ne (zmax a' aV) a'z
        by_cases bV : ℓ ∈ W
        · have hr₁ := CertM.rightOf_of_lt ord₁ (by rw [e₁]; exact List.mem_append_left _ aV)
            (by rw [e₁]; exact List.mem_append_left _ bV) ab
          obtain ⟨w, B, s, pass⟩ := c.c5 a' ℓ hl hr₁
          have nb := SideSys.NdAgree.not_mem_of_rightOf (ord₁.imp (fun lt => Nat.ne_of_lt lt))
            c.common.consecutive hl hr₁
          have nd : (ℓ :: σ).Nodup := List.nodup_cons.mpr ⟨fun h => nb (c.common.sub _ h), nσ⟩
          exact ⟨w, B, tr nd (by simpa using And.intro bV hσW) aV a'z s, pass⟩
        · obtain ⟨w, B, s, pass⟩ := c.last a' hl
          have s₂ := tr nσ hσW aV a'z s
          have nb : ℓ ∉ σ := fun h => bV (hσW _ h)
          have cfg : Y₂.Cfg σ := ⟨nσ, fun x hx => by rw [e₂]; exact List.mem_append_left _ (hσW _ hx)⟩
          have cfg' : Y₂.Cfg (ℓ :: σ) :=
            ⟨List.nodup_cons.mpr ⟨nb, nσ⟩, by simpa using And.intro bm cfg.2⟩
          obtain ⟨w', B', side⟩ := ax₂.exists_side am cfg'.1
          have ℓz : z < ℓ := by
            by_contra hle
            push_neg at hle
            exact bV (inW e₂ ord₂ ℓ bm hle)
          have cmp := SideSys.slen_eq_of_iso ax₂ am cfg cfg' (by simp [Nat.ne_of_lt ab]) (by
            intro d adj dep
            by_cases same : d = ℓ
            · rw [same] at adj
              exfalso
              rcases adj with h | h
              · obtain ⟨-, between⟩ := CertM.succOf_lt_le _ ord₂ h
                have := between z zl₂ a'lt
                omega
              · have := ofWord_succOf_lt _ ord₂ h
                omega
            · simp [same])
          rw [SideSys.slen_eq ax₂ am cfg s₂, SideSys.slen_eq ax₂ am cfg' side] at cmp
          have base := (ax₂.root am nσ cfg'.1 s₂ side).1
          exact ⟨w', B', side, by rwa [← cmp, ← base]⟩

theorem decision_of_loc {α : Type*} [LinearOrder α] {C : RankCtx α} {θ : ℕ} {lam idx : ℕ → ℕ}
    (ax : C.Axioms)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (idx 1)) {A B P u S S' : List α}
    (H : C.WordHyp θ A) (H' : C.WordHyp θ B)
    (hl : C.LongOcc θ A P u S) (hl' : C.LongOcc θ B P u S')
    {W T₁ T₂ : List ℕ} {q : ℕ}
    (loc : LocAt ((TState.ofWord C θ A).sys C) ((TState.ofWord C θ B).sys C) W T₁ T₂ P.length q)
    (transfer : ∀ kind seq σ, ((TState.ofWord C θ A).sys C).Cand lam idx kind seq σ →
      seq[0]? = some P.length → ((TState.ofWord C θ B).sys C).Cand lam idx kind seq σ) :
    P.length ∈ C.canCfgW θ lam idx (C.tieC θ lam idx A) A ↔
    P.length ∈ C.canCfgW θ lam idx (C.tieC θ lam idx B) B := by
  let a := P.length
  have ha := (TState.ofWord_occ_of_long ax H hl).1
  have hb := (TState.ofWord_occ_of_long ax H' hl').1
  have cert := loc.certR_iff transfer
  have key : ∀ t, (((TState.ofWord C θ A).sys C).WinsV lam idx t a ↔
      ((TState.ofWord C θ B).sys C).WinsV lam idx t a) ∧
      C.tieC θ lam idx B a = C.tieC θ lam idx A a := by
    intro t
    refine ⟨loc.winsV cert t, ?_⟩
    unfold RankCtx.tieC
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨r, p, u₀, v₀, mark, win⟩
      exact ⟨r, p, u₀, v₀, tieData_loc ax H' H loc.symm (fun b => (cert b).symm) hlam hl' hl rfl
        mark, win⟩
    · rintro ⟨r, p, u₀, v₀, mark, win⟩
      exact ⟨r, p, u₀, v₀, tieData_loc ax H H' loc cert hlam hl hl' rfl mark, win⟩
  change a ∈ _ ↔ a ∈ _
  rw [mem_canCfgW_iff ax H _ ha, mem_canCfgW_iff ax H' _ hb, (key True).2]
  exact (key _).1

theorem fixed_no_transfer (s : Final5.Stage3 m n 12 1) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {X A P u S : Wd m}
    (scan : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-137))
    (can : A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can)
    (turn : Turned s.val (tieCR s.val) X P u S)
    {X₀ : Wd m} (pX : X₀ <+: X) (pA : X₀ <+: A)
    {z : ℕ} {v : Wd m} (ov : OccAt (ctxR s.val) 63 X z v) (hz : P.length < z)
    (zend : z + v.length < X₀.length)
    (fix₁ : OwnVerdict ((TState.ofWord (ctxR s.val) 63 X).sys (ctxR s.val)) (thr n 12) z Bool.not)
    (fix₂ : OwnVerdict ((TState.ofWord (ctxR s.val) 63 A).sys (ctxR s.val)) (thr n 12) z Bool.not)
    (alt : ¬ P719a.Lr (X₀.drop (z + v.length)) ∨
      succOf P.length (TState.ofWord (ctxR s.val) 63 X).labels ≠ some z) : False := by
  classical
  letI := fbOrd m
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have hcan1 : ∀ X, s.val.can 1 X = Low.can1 n X := s.property.2.2 rfl
  have K := ctxR_std s.val (by decide) (by omega)
  have hτ : (ctxR s.val).τ + 1 ≤ 63 := by rw [ctxR_τ]; norm_num
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-137+88 ≤ n; linarith) scan
  obtain ⟨H', fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  have ou : OccAt (ctxR s.val) 63 X P.length u := ⟨P, S, turn.1, rfl⟩
  have hu : P.length + u.length ≤ z + v.length := occ_end_le K.ax hτ ou ov hz.le
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have hlong : (ctxR s.val).LongOcc 63 (X₀ ++ R) P u S := turn.1
  obtain ⟨S', hl'⟩ := L519.longOcc_common_prefix (R' := R') hlong (by omega)
  have ez : L510.EndIn (ctxR s.val) 63 (X₀ ++ R) X₀ z := by
    obtain ⟨Pz, Sz, hlz, hPz⟩ := ov
    refine ⟨v, Sz, ?_, zend⟩
    have : (X₀ ++ R).take z = Pz := by rw [hlz.1, ← hPz, List.append_assoc, List.take_left]
    rw [this]; exact hlz
  obtain ⟨V, B₁, B₂, l₁, l₂, inV⟩ := L510.longStarts_split (R' := R') ez
  have e₁ : (TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).labels = (V ++ [z]) ++ B₁ := by
    rw [TState.ofWord_labels K.ax H, l₁]; simp
  have e₂ : (TState.ofWord (ctxR s.val) 63 (X₀ ++ R')).labels = (V ++ [z]) ++ B₂ := by
    rw [TState.ofWord_labels K.ax H', l₂]; simp
  have zW : z ∈ V ++ [z] := by simp
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have big₁ : ∀ b ∈ B₁, z < b := by
    intro b hb
    have o := ord₁
    rw [e₁] at o
    exact (List.pairwise_append.mp o).2.2 z zW b hb
  have en : ∀ i ∈ V ++ [z], L510.EndIn (ctxR s.val) 63 (X₀ ++ R) X₀ i := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (inV i hi).2.1
    · rw [List.mem_singleton.mp hi]; exact ez
  have zmax : ∀ i ∈ V ++ [z], i ≤ z := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (inV i hi).1.le
    · rw [List.mem_singleton.mp hi]
  have aV : P.length ∈ V := by
    have hm : P.length ∈ (TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).labels :=
      (TState.ofWord_occ_of_long K.ax H hlong).1
    rw [e₁] at hm
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h | h
      · exact h
      · have := List.mem_singleton.mp h
        omega
    · exact absurd (big₁ _ h) (by omega)
  have aW : P.length ∈ V ++ [z] := List.mem_append_left _ aV
  have hw := prefix_sides_w s hn H H' e₁ e₂ en zW zmax
  have hsw : ∀ ρ : List ℕ, ρ.Nodup → (∀ c ∈ ρ, c ∈ V ++ [z]) → ∀ i ∈ V ++ [z], i ≠ z →
      ∀ (w : Wd m) (B : ℕ),
      ((TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).sys (ctxR s.val)).Side ρ i w B ↔
        ((TState.ofWord (ctxR s.val) 63 (X₀ ++ R')).sys (ctxR s.val)).Side ρ i w B :=
    fun ρ nρ hρ i hi hiz w B => hw ρ nρ hρ i hi (fun e => absurd e hiz) w B
  have hfull : succOf P.length (TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).labels = some z →
      SideEqOn ((TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).sys (ctxR s.val))
        ((TState.ofWord (ctxR s.val) 63 (X₀ ++ R')).sys (ctxR s.val)) (· ∈ V ++ [z]) := by
    intro hsz
    rcases alt with two | nadj
    · exact prefix_sides s.val hT hcan1 odd hn H H' e₁ e₂ en zW zmax ov two
    · exact absurd hsz nadj
  have transfer : ∀ kind seq σ,
      ((TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).sys (ctxR s.val)).Cand (thr n 12) mSeq kind seq σ →
      seq[0]? = some P.length →
      ((TState.ofWord (ctxR s.val) 63 (X₀ ++ R')).sys (ctxR s.val)).Cand (thr n 12) mSeq kind seq σ :=
    fun kind seq σ c h0 => fixed_candidate e₁ e₂ (H.sysAx K.ax) (H'.sysAx K.ax) ord₁ ord₂ zW zmax
      fix₁ fix₂ hsw aW (by omega) hfull c h0
  have zl : z ∈ (TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).labels := by rw [e₁]; simp
  have al : P.length ∈ (TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).labels := by rw [e₁]; simp [aV]
  obtain ⟨q, hq⟩ : ∃ q, succOf P.length (TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).labels = some q := by
    cases h : succOf P.length (TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).labels with
    | none => exact (succOf_none_lt _ ord₁ al zl hz h).elim
    | some q => exact ⟨q, rfl⟩
  obtain ⟨-, between⟩ := CertM.succOf_lt_le _ ord₁ hq
  have qz : q ≤ z := between z zl hz
  have qW : q ∈ V ++ [z] := by
    have hm := succOf_mem _ hq
    rw [e₁] at hm
    rcases List.mem_append.mp hm with h | h
    · exact h
    · have := big₁ _ h
      omega
  have nd₁ := TState.ofWord_nodup K.ax H
  rw [e₁] at nd₁
  have hqW : succOf P.length (V ++ [z]) = some q := by
    have h := hq
    rw [e₁] at h
    exact (succOf_append_iff _ _ nd₁ qW).mp h
  obtain ⟨hlam, -, -⟩ := thr_ok (by decide : 4 ≤ 12) (by omega : 32*12+14 ≤ n)
  have dec : P.length ∈ (ctxR s.val).canCfgW 63 (thr n 12) mSeq
        ((ctxR s.val).tieC 63 (thr n 12) mSeq (X₀ ++ R)) (X₀ ++ R) ↔
      P.length ∈ (ctxR s.val).canCfgW 63 (thr n 12) mSeq
        ((ctxR s.val).tieC 63 (thr n 12) mSeq (X₀ ++ R')) (X₀ ++ R') := by
    by_cases qz' : q = z
    · rw [qz'] at hqW hq
      have loc : LocAt ((TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).sys (ctxR s.val))
          ((TState.ofWord (ctxR s.val) 63 (X₀ ++ R')).sys (ctxR s.val)) (V ++ [z]) B₁ B₂
          P.length z :=
        ⟨H.sysAx K.ax, H'.sysAx K.ax, e₁, e₂, hfull hq, aW, hqW⟩
      exact decision_of_loc K.ax hlam H H' hlong hl' loc transfer
    · have hqV : q ∈ V := by
        rcases List.mem_append.mp qW with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h) qz'
      have e₁' : (TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).labels = V ++ (z :: B₁) := by
        rw [e₁]; simp
      have e₂' : (TState.ofWord (ctxR s.val) 63 (X₀ ++ R')).labels = V ++ (z :: B₂) := by
        rw [e₂]; simp
      have side' : SideEqOn ((TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).sys (ctxR s.val))
          ((TState.ofWord (ctxR s.val) 63 (X₀ ++ R')).sys (ctxR s.val)) (· ∈ V) :=
        fun ρ nρ hρ i hi w B => hsw ρ nρ (fun c hc => List.mem_append_left _ (hρ c hc)) i
          (List.mem_append_left _ hi) (by have := (inV i hi).1; omega) w B
      have hqV' : succOf P.length V = some q :=
        (succOf_append_iff _ _ (List.nodup_append.mp nd₁).1 hqV).mp hqW
      have loc : LocAt ((TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).sys (ctxR s.val))
          ((TState.ofWord (ctxR s.val) 63 (X₀ ++ R')).sys (ctxR s.val)) V (z :: B₁) (z :: B₂)
          P.length q :=
        ⟨H.sysAx K.ax, H'.sysAx K.ax, e₁', e₂', side', aV, hqV'⟩
      exact decision_of_loc K.ax hlam H H' hlong hl' loc transfer
  have win : P.length ∈ (ctxR s.val).canCfgW (5*12+3) (thr n 12) mSeq
      (tieCR s.val (X₀ ++ R')) (X₀ ++ R') := dec.mp turn.2
  rw [fixed] at win
  exact List.not_mem_nil win

def SmallVerdict (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 12 1) {Y : Wd m}, (ctxR s.val).WordHyp 63 Y →
    ∀ {i : ℕ} {v : Wd m}, OccAt (ctxR s.val) 63 Y i v →
      (∀ c ∈ (ctxR s.val).Root, FracPower c v → v.length < 77 * c.length) →
      OwnVerdict ((TState.ofWord (ctxR s.val) 63 Y).sys (ctxR s.val)) (thr n 12) i Bool.not

def SmallAdjRun (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 12 1) {X A L P u S : Wd m},
    X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-137) → A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can →
    L <+: X → L <+: A → Turned s.val (tieCR s.val) X P u S → P.length+u.length < L.length →
    ∀ {i : ℕ} {v : Wd m}, OccAt (ctxR s.val) 63 X i v → P.length < i → i + v.length < L.length →
      succOf P.length (TState.ofWord (ctxR s.val) 63 X).labels = some i →
      P719a.Lr (L.drop (i + v.length)) →
      ∃ c ∈ (ctxR s.val).Root, FracPower c v ∧ 77 * c.length ≤ v.length

theorem strictLarge_of (odd : n % 2 = 1) (hn : 449 ≤ n) (sv : SmallVerdict m n)
    (sa : SmallAdjRun m n) : StrictLarge m n := by
  intro s X A L P u S scan can pX pA turn inL i v ov Pi iL
  by_contra hno
  push_neg at hno
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-137+88 ≤ n; linarith) scan
  obtain ⟨H', -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  have fix₁ := sv s H ov hno
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have ovA : OccAt (ctxR s.val) 63 (L ++ R') i v := occ_common ov iL
  have fix₂ := sv s H' ovA hno
  by_cases two : P719a.Lr (L.drop (i + v.length))
  · by_cases adj : succOf P.length (TState.ofWord (ctxR s.val) 63 (L ++ R)).labels = some i
    · obtain ⟨c, hc, fc, big⟩ := sa s scan can (List.prefix_append _ _) (List.prefix_append _ _)
        turn inL ov Pi iL adj two
      have := hno c hc fc
      omega
    · exact fixed_no_transfer s odd hn scan can turn (List.prefix_append _ _)
        (List.prefix_append _ _) ov Pi iL fix₁ fix₂ (Or.inr adj)
  · exact fixed_no_transfer s odd hn scan can turn (List.prefix_append _ _)
      (List.prefix_append _ _) ov Pi iL fix₁ fix₂ (Or.inl two)

theorem rankTwoProduct_of_small (odd : n % 2 = 1) (hn : 449 ≤ n) (sv : SmallVerdict m n)
    (sa : SmallAdjRun m n) : RankTwoProduct m n 12 :=
  rankTwoProduct_of_strictLarge odd hn (strictLarge_of odd hn sv sa)

end BurnsideOdd.Sp12V
