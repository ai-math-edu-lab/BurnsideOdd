import BurnsideOdd.Toggle
import BurnsideOdd.Cert

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

variable {α ι : Type*}

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.update_left_eq (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P₁ x k y S₁ N₂ b : List α}
    (hL : L = (P₁ ++ x ++ k) ++ N₂) (hsep : C.Sep N₂)
    (hM : C.MaxOcc P₁ (x ++ k ++ y) S₁) (hyS : y ++ S₁ = N₂ ++ (u ++ R))
    (hb : b ∈ C.Root) (hzb : FracPower b (x ++ k ++ y))
    (hk : (C.τ + 1) * b.length ≤ k.length) (hSle : C.S ≤ C.τ + 1)
    (hab : a.length = b.length) :
    ∃ Ml, Ml ≠ [] ∧ N₂ = Ml ++ D₁ ∧ L' = (P₁ ++ x ++ k) ++ Ml ∧
      ∃ y' S', Ml ++ (D₃ ++ v' ++ E₃ ++ R') = y' ++ S' ∧ C.MaxOcc P₁ (x ++ k ++ y') S' ∧
        y'.length < y.length + (C.S * b.length + b.length) ∧
        y.length < y'.length + (C.S * b.length + b.length) := by
  have hbl := (hC.root_primitive b hb).length_pos
  have T' := T
  rw [hL] at T'
  obtain ⟨w, bw, hbw, hw, hwN, hwlen⟩ := hsep
  obtain ⟨Ml, hMl, hN₂, hL'⟩ := hC.isolated_left T' hbw hw hwN hwlen
  refine ⟨Ml, hMl, hN₂, hL', ?_⟩
  have hyS' : y ++ S₁ = Ml ++ (D₁ ++ (u ++ R)) := by
    rw [hyS, hN₂]
    simp [List.append_assoc]
  have main : ∀ X, y = Ml ++ X → D₁ ++ (u ++ R) = X ++ S₁ →
      ∃ y' S', Ml ++ (D₃ ++ v' ++ E₃ ++ R') = y' ++ S' ∧ C.MaxOcc P₁ (x ++ k ++ y') S' ∧
        y'.length < y.length + (C.S * b.length + b.length) ∧
        y.length < y'.length + (C.S * b.length + b.length) := by
    intro X hyX hXS
    have hno : ∀ as, X = (D₁ ++ u) ++ as → R = as ++ S₁ → False := by
      intro as hXa hRa
      have hfr : C.IsFrac ((x ++ k ++ Ml ++ D₁) ++ u ++ as) := by
        have e : (x ++ k ++ Ml ++ D₁) ++ u ++ as = x ++ k ++ y := by
          rw [hyX, hXa]
          simp [List.append_assoc]
        rw [e]
        exact hM.1
      have hLe : L = P₁ ++ (x ++ k ++ Ml ++ D₁) := by
        rw [hL, hN₂]
        simp [List.append_assoc]
      have h0 := (hmax.2 (x ++ k ++ Ml ++ D₁) as P₁ S₁ hLe hRa hfr).1
      have hl := congrArg List.length h0
      simp only [List.length_append, List.length_nil] at hl
      exact hMl (List.eq_nil_of_length_eq_zero (by omega))
    have hXS' : (D₁ ++ u) ++ R = X ++ S₁ := by
      rw [List.append_assoc]
      exact hXS
    rcases List.append_eq_append_iff.mp hXS' with ⟨as, hXa, hRa⟩ | ⟨U', hDu, hS₁U⟩
    · exact (hno as hXa hRa).elim
    · by_cases hU' : U' = []
      · exfalso
        apply hno []
        · rw [hU'] at hDu
          simpa using hDu.symm
        · rw [hS₁U, hU']
          simp
      · have hL'' : L' = P₁ ++ (x ++ k ++ Ml) := by
          rw [hL']
          simp [List.append_assoc]
        have e : (x ++ k ++ Ml) ++ X = x ++ k ++ y := by
          rw [hyX]
          simp [List.append_assoc]
        have hz : C.MaxOcc P₁ ((x ++ k ++ Ml) ++ X) (U' ++ R) := by
          rw [e, ← hS₁U]
          exact hM
        have hzb' : FracPower b ((x ++ k ++ Ml) ++ X) := by
          rw [e]
          exact hzb
        have hlen : (C.τ + 1) * b.length ≤ (x ++ k ++ Ml).length := by
          simp only [List.length_append]
          omega
        obtain ⟨hXlen, Y, S', hB, hMn, hall⟩ :=
          hC.lemma_4_44_left_eq ha hA hmax hv h1 h2 T hv' hL'' hDu hU' hz hb hzb' hlen hSle hab
        obtain ⟨c, hc, hcf⟩ := hMn.1
        obtain ⟨-, hYlen⟩ := hall c hc hcf
        have hyl : y.length = Ml.length + X.length := by rw [hyX, List.length_append]
        refine ⟨Ml ++ Y, S', by rw [hB]; simp [List.append_assoc], ?_, ?_, ?_⟩
        · have e2 : x ++ k ++ (Ml ++ Y) = (x ++ k ++ Ml) ++ Y := by
            simp [List.append_assoc]
          rw [e2]
          exact hMn
        · rw [List.length_append]
          omega
        · rw [List.length_append]
          omega
  rcases List.append_eq_append_iff.mp hyS' with ⟨B, hMlB, hS₁⟩ | ⟨X, hyX, hXS⟩
  · by_cases hB : B = []
    · exact main [] (by simp [hMlB, hB]) (by simp [hS₁, hB])
    · have hM' : C.MaxOcc P₁ (x ++ k ++ y) (B ++ (D₃ ++ v' ++ E₃ ++ R')) := by
        rw [hS₁] at hM
        exact hM.change_right hB
      exact ⟨y, B ++ (D₃ ++ v' ++ E₃ ++ R'), by rw [hMlB]; simp [List.append_assoc], hM',
        by omega, by omega⟩
  · exact main X hyX hXS

theorem Axioms.update_right_eq (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P₁ x k y S₁ N₁ b : List α}
    (hR : R = N₁ ++ (k ++ y ++ S₁)) (hsep : C.Sep N₁)
    (hM : C.MaxOcc P₁ (x ++ k ++ y) S₁) (hPx : P₁ ++ x = (L ++ u) ++ N₁)
    (hb : b ∈ C.Root) (hzb : FracPower b (x ++ k ++ y))
    (hk : (C.τ + 1) * b.length ≤ k.length) (hSle : C.S ≤ C.τ + 1)
    (hab : a.length = b.length) :
    ∃ Mr, Mr ≠ [] ∧ N₁ = E₂ ++ Mr ∧ R' = Mr ++ (k ++ y ++ S₁) ∧
      ∃ P' x', (L' ++ D₃ ++ v' ++ E₃) ++ Mr = P' ++ x' ∧ C.MaxOcc P' (x' ++ k ++ y) S₁ ∧
        x'.length < x.length + (C.S * b.length + b.length) ∧
        x.length < x'.length + (C.S * b.length + b.length) := by
  have hbl := (hC.root_primitive b hb).length_pos
  have T' := T
  rw [hR] at T'
  obtain ⟨w, bw, hbw, hw, hwN, hwlen⟩ := hsep
  obtain ⟨Mr, hMr, hN₁, hR'⟩ := hC.isolated_right T' hbw hw hwN hwlen
  refine ⟨Mr, hMr, hN₁, hR', ?_⟩
  have hPx' : P₁ ++ x = ((L ++ u) ++ E₂) ++ Mr := by
    rw [hPx, hN₁]
    simp [List.append_assoc]
  have main : ∀ X, x = X ++ Mr → P₁ ++ X = (L ++ u) ++ E₂ →
      ∃ P' x', (L' ++ D₃ ++ v' ++ E₃) ++ Mr = P' ++ x' ∧ C.MaxOcc P' (x' ++ k ++ y) S₁ ∧
        x'.length < x.length + (C.S * b.length + b.length) ∧
        x.length < x'.length + (C.S * b.length + b.length) := by
    intro X hxX hPX
    have hno : ∀ as, L = P₁ ++ as → X = as ++ (u ++ E₂) → False := by
      intro as hLa hXa
      have hfr : C.IsFrac (as ++ u ++ (E₂ ++ Mr ++ k ++ y)) := by
        have e : as ++ u ++ (E₂ ++ Mr ++ k ++ y) = x ++ k ++ y := by
          rw [hxX, hXa]
          simp [List.append_assoc]
        rw [e]
        exact hM.1
      have hRe : R = (E₂ ++ Mr ++ k ++ y) ++ S₁ := by
        rw [hR, hN₁]
        simp [List.append_assoc]
      have h0 := (hmax.2 as (E₂ ++ Mr ++ k ++ y) P₁ S₁ hLa hRe hfr).2
      have hl := congrArg List.length h0
      simp only [List.length_append, List.length_nil] at hl
      exact hMr (List.eq_nil_of_length_eq_zero (by omega))
    have hPX' : P₁ ++ X = L ++ (u ++ E₂) := by
      rw [hPX]
      simp [List.append_assoc]
    rcases List.append_eq_append_iff.mp hPX' with ⟨as, hLa, hXa⟩ | ⟨U', hP₁U, hUE⟩
    · exact (hno as hLa hXa).elim
    · by_cases hU' : U' = []
      · exfalso
        apply hno []
        · rw [hP₁U, hU']
          simp
        · rw [hU'] at hUE
          simpa using hUE.symm
      · have hR'' : R' = (Mr ++ k ++ y) ++ S₁ := by
          rw [hR']
          simp [List.append_assoc]
        have e : X ++ (Mr ++ k ++ y) = x ++ k ++ y := by
          rw [hxX]
          simp [List.append_assoc]
        have hz : C.MaxOcc (L ++ U') (X ++ (Mr ++ k ++ y)) S₁ := by
          rw [e, ← hP₁U]
          exact hM
        have hzb' : FracPower b (X ++ (Mr ++ k ++ y)) := by
          rw [e]
          exact hzb
        have hlen : (C.τ + 1) * b.length ≤ (Mr ++ k ++ y).length := by
          simp only [List.length_append]
          omega
        obtain ⟨hXlen, P', Y, hB, hMn, hall⟩ :=
          hC.lemma_4_44_right_eq ha hA hmax hv h1 h2 T hv' hR'' hUE hU' hz hb hzb' hlen hSle hab
        obtain ⟨c, hc, hcf⟩ := hMn.1
        obtain ⟨-, hYlen⟩ := hall c hc hcf
        have hxl : x.length = X.length + Mr.length := by rw [hxX, List.length_append]
        refine ⟨P', Y ++ Mr, by rw [hB]; simp [List.append_assoc], ?_, ?_, ?_⟩
        · have e2 : (Y ++ Mr) ++ k ++ y = Y ++ (Mr ++ k ++ y) := by
            simp [List.append_assoc]
          rw [e2]
          exact hMn
        · rw [List.length_append]
          omega
        · rw [List.length_append]
          omega
  rcases List.append_eq_append_iff.mp hPx' with ⟨as, hLas, hxas⟩ | ⟨B, hP₁B, hMrB⟩
  · exact main as hxas hLas.symm
  · by_cases hB : B = []
    · exact main [] (by simp [hMrB, hB]) (by simp [hP₁B, hB])
    · have hM' : C.MaxOcc ((L' ++ D₃ ++ v' ++ E₃) ++ B) (x ++ k ++ y) S₁ := by
        rw [hP₁B] at hM
        exact hM.change_left hB
      exact ⟨(L' ++ D₃ ++ v' ++ E₃) ++ B, x, by rw [hMrB]; simp [List.append_assoc], hM',
        by omega, by omega⟩

end RankCtx

theorem TState.occ_step_succ_eq [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j)
    {P x k y S b : List α} (h : s.Occ C i P x k y S b)
    {P₂ x₂ k₂ y₂ S₂ b₂ : List α} (h₂ : s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂)
    (hbb : b₂.length = b.length)
    {Q x' k' y' S' b' : List α} (h' : (s.step C j).Occ C i Q x' k' y' S' b') :
    k' = k ∧ x' = x ∧ y'.length < y.length + (C.S * b.length + b.length) ∧
      y.length < y'.length + (C.S * b.length + b.length) := by
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  obtain ⟨hM₂, hb₂, hfb₂, hkb₂⟩ := occAux_data _ _ _ h₂
  obtain ⟨hM', -, -, -⟩ := occAux_data _ _ _ h'
  have hs' := hs
  obtain ⟨-, yp, cl, hi⟩ := hs'
  obtain ⟨N₁, N₂, -, hsN₂, -, -, hP₂, hyS⟩ :=
    occAux_adj hC s.tail [] s.head yp cl hi hnd hij h h₂
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, h1, h2, T, hv'⟩ :=
    TState.turn_data hC hτS hs h₂
  have hu₂ : (x₂ ++ k₂ ++ y₂).length = x₂.length + k₂.length + y₂.length := by
    simp only [List.length_append]
  have hal : a.length = b₂.length :=
    hC.root_length_eq hb₂ ha hfb₂ (RankCtx.IsCompl.fracPower hv) (by omega)
  have hA : P₂ ++ (x₂ ++ k₂ ++ y₂) ++ S₂ ∈ C.Can := by
    rw [← TState.occ_word h₂]
    exact hs.1
  obtain ⟨Ml, -, -, hL', y'', S'', hB, hMn, hup, hlow⟩ :=
    hC.update_left_eq ha hA hM₂ hv h1 h2 T hv' hP₂ hsN₂ hM hyS hb hfb hkb hSle (hal.trans hbb)
  obtain ⟨hk', hQx⟩ := occAux_step_pred s.tail [] s.head hnd hij h h'
  subst hk'
  have hw : (s.step C j).word = P ++ (x ++ k' ++ y'') ++ S'' := by
    rw [TState.step_word_of_occ hC hS1 hSle hτS s hs h₂ ha hv, T.hres, hL']
    have e : (P ++ x ++ k') ++ Ml ++ D₃ ++ v' ++ E₃ ++ R' =
        (P ++ x ++ k') ++ (Ml ++ (D₃ ++ v' ++ E₃ ++ R')) := by simp [List.append_assoc]
    rw [e, hB]
    simp [List.append_assoc]
  have hw' := TState.occ_word h'
  have hS : y' ++ S' = y'' ++ S'' := by
    have e1 : (Q ++ x' ++ k') ++ (y' ++ S') = (P ++ x ++ k') ++ (y'' ++ S'') := by
      have := hw'.symm.trans hw
      simpa [List.append_assoc] using this
    rw [hQx] at e1
    exact List.append_cancel_left e1
  have hfb' : FracPower b k' := RankCtx.fracPower_core hfb
  obtain ⟨hxx, hyy⟩ := hC.maxOcc_unique hM' hMn hQx hS hb hfb' hkb
  refine ⟨rfl, ?_, ?_, ?_⟩
  ·
    have := congrArg List.length hQx
    exact hxx
  · rw [hyy]; exact hup
  · rw [hyy]; exact hlow

theorem TState.occ_step_pred_eq [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {p a : ι}
    (hpa : succOf p s.labels = some a)
    {P x k y S b : List α} (h : s.Occ C a P x k y S b)
    {P₂ x₂ k₂ y₂ S₂ b₂ : List α} (h₂ : s.Occ C p P₂ x₂ k₂ y₂ S₂ b₂)
    (hbb : b₂.length = b.length)
    {Q x' k' y' S' b' : List α} (h' : (s.step C p).Occ C a Q x' k' y' S' b') :
    k' = k ∧ y' = y ∧ x'.length < x.length + (C.S * b.length + b.length) ∧
      x.length < x'.length + (C.S * b.length + b.length) := by
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  obtain ⟨hM₂, hb₂, hfb₂, hkb₂⟩ := occAux_data _ _ _ h₂
  obtain ⟨hM', -, -, -⟩ := occAux_data _ _ _ h'
  have hs' := hs
  obtain ⟨-, yp, cl, hi⟩ := hs'
  obtain ⟨N₁, N₂, hsN₁, -, hS₂, hPx, -, -⟩ :=
    occAux_adj hC s.tail [] s.head yp cl hi hnd hpa h₂ h
  obtain ⟨c, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', hc, hv, h1, h2, T, hv'⟩ :=
    TState.turn_data hC hτS hs h₂
  have hu₂ : (x₂ ++ k₂ ++ y₂).length = x₂.length + k₂.length + y₂.length := by
    simp only [List.length_append]
  have hcl : c.length = b₂.length :=
    hC.root_length_eq hb₂ hc hfb₂ (RankCtx.IsCompl.fracPower hv) (by omega)
  have hA : P₂ ++ (x₂ ++ k₂ ++ y₂) ++ S₂ ∈ C.Can := by
    rw [← TState.occ_word h₂]
    exact hs.1
  obtain ⟨Mr, -, -, hR', P'', x'', hB, hMn, hup, hlow⟩ :=
    hC.update_right_eq hc hA hM₂ hv h1 h2 T hv' hS₂ hsN₁ hM hPx hb hfb hkb hSle (hcl.trans hbb)
  obtain ⟨hk', hyS⟩ := occAux_step_succ s.tail [] s.head hnd hpa h h'
  subst hk'
  have hw : (s.step C p).word = P'' ++ (x'' ++ k' ++ y) ++ S := by
    rw [TState.step_word_of_occ hC hS1 hSle hτS s hs h₂ hc hv, T.hres, hR']
    have e : L' ++ D₃ ++ v' ++ E₃ ++ (Mr ++ (k' ++ y ++ S)) =
        ((L' ++ D₃ ++ v' ++ E₃) ++ Mr) ++ (k' ++ y ++ S) := by simp [List.append_assoc]
    rw [e, hB]
    simp [List.append_assoc]
  have hw' := TState.occ_word h'
  have hP : P'' ++ x'' = Q ++ x' := by
    have e1 : (P'' ++ x'') ++ (k' ++ (y ++ S)) = (Q ++ x') ++ (k' ++ (y' ++ S')) := by
      have := hw.symm.trans hw'
      simpa [List.append_assoc] using this
    rw [hyS] at e1
    exact List.append_cancel_right e1
  have hfb' : FracPower b k' := RankCtx.fracPower_core hfb
  obtain ⟨hxx, hyy⟩ := hC.maxOcc_unique hMn hM' hP hyS.symm hb hfb' hkb
  refine ⟨rfl, hyy.symm, ?_, ?_⟩
  · rw [← hxx]; exact hup
  · rw [← hxx]; exact hlow

theorem TState.side_step_succ_u_eq [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j) {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    {P₂ x₂ k₂ y₂ S₂ b₂ : List α} (h₂ : s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂)
    (hbb : b₂.length = b.length)
    {z z' : List α} {B B' : ℕ} (h : s.Side C [] i z B) (h' : s.Side C [j] i z' B') :
    B = b.length ∧ B' = b.length ∧
      z.length < z'.length + (C.S * b.length + b.length) ∧
      z'.length < z.length + (C.S * b.length + b.length) := by
  have hne : i ≠ j := succOf_ne s.labels hnd hij
  have m₁ : i ∉ ([] : List ι) := by simp
  have m₂ : i ∉ [j] := by simp [hne]
  rw [TState.side_of_not_mem m₁] at h
  rw [TState.side_of_not_mem m₂] at h'
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, ho₁, rfl, rfl⟩ := h
  obtain ⟨P₃, x₃, k₃, y₃, S₃, b₃, ho₃, rfl, rfl⟩ := h'
  have ho₁' : s.Occ C i P₁ x₁ k₁ y₁ S₁ b₁ := ho₁
  have ho₃' : (s.step C j).Occ C i P₃ x₃ k₃ y₃ S₃ b₃ := ho₃
  obtain ⟨-, hx, hk, hy, -, hbl⟩ := TState.occ_unique hC ho ho₁'
  obtain ⟨hk₃, hx₃, hn1, hn2⟩ :=
    TState.occ_step_succ_eq hC hS1 hSle hτS s hs hnd hij ho h₂ hbb ho₃'
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨-, hb₃, hfb₃, -⟩ := occAux_data _ _ _ ho₃'
  have hbl₃ : b₃.length = b.length := by
    rw [hk₃] at hfb₃
    exact hC.root_length_eq hb hb₃ (RankCtx.fracPower_core hfb) (RankCtx.fracPower_core hfb₃) hkb
  refine ⟨hbl, hbl₃, ?_, ?_⟩
  · rw [← hx, ← hk, ← hy, hk₃, hx₃]
    simp only [List.length_append]
    omega
  · rw [← hx, ← hk, ← hy, hk₃, hx₃]
    simp only [List.length_append]
    omega

end BurnsideOdd
