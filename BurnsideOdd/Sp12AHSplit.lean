import BurnsideOdd.Sp12AHRed
import BurnsideOdd.Sp12AHMax
import BurnsideOdd.Sp12AHCover

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AH

open RankCtx RankR Ind S71 S71b S71c GapMid Sp12C Sp12X Sp12Y Sp12R Sp12V Low

variable {m n : ℕ}

theorem compl_suffix {a₀ a₁ v₀ v₁ x₀ x₁ K : Wd m} {N : ℕ}
    (l₀ : v₀ ++ FreeGroup.invRev (x₀ ++ K) = (List.replicate N (FreeGroup.invRev a₀)).flatten)
    (l₁ : v₁ ++ FreeGroup.invRev (x₁ ++ K) = (List.replicate N (FreeGroup.invRev a₁)).flatten)
    (hl : a₁.length = a₀.length) (hp : 0 < a₀.length) (hK : a₀.length ≤ K.length) :
    v₀ <:+ v₁ ∨ v₁ <:+ v₀ := by
  have q₀ : (FreeGroup.invRev a₀).length = a₀.length := FreeGroup.invRev_length
  have q₁ : (FreeGroup.invRev a₁).length = a₀.length := by rw [FreeGroup.invRev_length, hl]
  have L₀ : ∀ i, i < v₀.length + (x₀ ++ K).length →
      (v₀ ++ FreeGroup.invRev (x₀ ++ K))[i]? = pw (FreeGroup.invRev a₀) i := by
    intro i hi
    rw [l₀]; apply flat_letter; rw [← l₀]
    simp only [List.length_append, FreeGroup.invRev_length] at hi ⊢; omega
  have L₁ : ∀ i, i < v₁.length + (x₁ ++ K).length →
      (v₁ ++ FreeGroup.invRev (x₁ ++ K))[i]? = pw (FreeGroup.invRev a₁) i := by
    intro i hi
    rw [l₁]; apply flat_letter; rw [← l₁]
    simp only [List.length_append, FreeGroup.invRev_length] at hi ⊢; omega
  let G₀ : ℕ → Option (Fin m × Bool) := fun t => pw (FreeGroup.invRev a₀) (t + v₀.length)
  let G₁ : ℕ → Option (Fin m × Bool) := fun t => pw (FreeGroup.invRev a₁) (t + v₁.length)
  have hG₀ : ∀ t, G₀ (t + a₀.length) = G₀ t := by
    intro t
    show pw _ (t + a₀.length + v₀.length) = pw _ (t + v₀.length)
    rw [show t + a₀.length + v₀.length = (t + v₀.length) + (FreeGroup.invRev a₀).length by
      rw [q₀]; omega, pw_add_length]
  have hG₁ : ∀ t, G₁ (t + a₀.length) = G₁ t := by
    intro t
    show pw _ (t + a₀.length + v₁.length) = pw _ (t + v₁.length)
    rw [show t + a₀.length + v₁.length = (t + v₁.length) + (FreeGroup.invRev a₁).length by
      rw [q₁]; omega, pw_add_length]
  have onK₀ : ∀ t, t < K.length → G₀ t = (FreeGroup.invRev K)[t]? := by
    intro t ht
    show pw _ (t + v₀.length) = _
    rw [← L₀ _ (by simp; omega), show t + v₀.length = v₀.length + t by omega, get_right,
      FreeGroup.invRev_append, List.getElem?_append_left (by rw [FreeGroup.invRev_length]; exact ht)]
  have onK₁ : ∀ t, t < K.length → G₁ t = (FreeGroup.invRev K)[t]? := by
    intro t ht
    show pw _ (t + v₁.length) = _
    rw [← L₁ _ (by simp; omega), show t + v₁.length = v₁.length + t by omega, get_right,
      FreeGroup.invRev_append, List.getElem?_append_left (by rw [FreeGroup.invRev_length]; exact ht)]
  have agree : ∀ t, G₀ t = G₁ t := agree_all hG₀ hG₁ hp 0
    (fun t ht => by rw [Nat.zero_add, onK₀ t (by omega), onK₁ t (by omega)])
  obtain ⟨M, hM⟩ : ∃ M, M = v₀.length + v₁.length + 1 := ⟨_, rfl⟩
  have hMa : M ≤ a₀.length * M := Nat.le_mul_of_pos_left M hp
  have back₀ : ∀ j, j < v₀.length → v₀[v₀.length - 1 - j]? = G₀ (a₀.length * M - 1 - j) := by
    intro j hj
    have e1 : v₀[v₀.length - 1 - j]? = (v₀ ++ FreeGroup.invRev (x₀ ++ K))[v₀.length - 1 - j]? :=
      (List.getElem?_append_left (by omega)).symm
    rw [e1, L₀ _ (by simp; omega)]
    show _ = pw _ (a₀.length * M - 1 - j + v₀.length)
    rw [show a₀.length * M - 1 - j + v₀.length = (v₀.length - 1 - j) + (FreeGroup.invRev a₀).length * M by
      rw [q₀]; omega, Sp12V.pw_add_mul]
  have back₁ : ∀ j, j < v₁.length → v₁[v₁.length - 1 - j]? = G₁ (a₀.length * M - 1 - j) := by
    intro j hj
    have e1 : v₁[v₁.length - 1 - j]? = (v₁ ++ FreeGroup.invRev (x₁ ++ K))[v₁.length - 1 - j]? :=
      (List.getElem?_append_left (by omega)).symm
    rw [e1, L₁ _ (by simp; omega)]
    show _ = pw _ (a₀.length * M - 1 - j + v₁.length)
    rw [show a₀.length * M - 1 - j + v₁.length = (v₁.length - 1 - j) + (FreeGroup.invRev a₁).length * M by
      rw [q₁]; omega, Sp12V.pw_add_mul]
  have key : ∀ j, j < v₀.length → j < v₁.length →
      v₀[v₀.length - 1 - j]? = v₁[v₁.length - 1 - j]? :=
    fun j h0 h1 => by rw [back₀ j h0, back₁ j h1, agree]
  rcases le_total v₀.length v₁.length with h | h
  · left
    rw [← List.reverse_prefix]
    apply prefix_of_getElem? (by simpa using h)
    intro i hi
    simp only [List.length_reverse] at hi
    rw [List.getElem?_reverse hi, List.getElem?_reverse (by omega)]
    exact key i hi (by omega)
  · right
    rw [← List.reverse_prefix]
    apply prefix_of_getElem? (by simpa using h)
    intro i hi
    simp only [List.length_reverse] at hi
    rw [List.getElem?_reverse hi, List.getElem?_reverse (by omega)]
    exact (key i (by omega) hi).symm

theorem spell_left {P : Wd m} (hP : FreeGroup.IsReduced P) (c₀ : Fin m × Bool) :
    ∃ L₀ c e, P = L₀ ++ List.replicate e c ∧ (L₀ = [] ∨ (1 ≤ e ∧ ∀ z ∈ L₀.getLast?, z.1 ≠ c.1)) := by
  by_cases h0 : P = []
  · exact ⟨[], c₀, 0, by simp [h0], Or.inl rfl⟩
  · obtain ⟨L₀, c, e, hL, he, hz⟩ := Rank2.syl_last hP h0
    exact ⟨L₀, c, e, hL, Or.inr ⟨he, hz⟩⟩

theorem spell_right {S : Wd m} (hS : FreeGroup.IsReduced S) (d₀ : Fin m × Bool) :
    ∃ d g S₀, S = List.replicate g d ++ S₀ ∧ (S₀ = [] ∨ (1 ≤ g ∧ ∀ z ∈ S₀.head?, z.1 ≠ d.1)) := by
  by_cases h0 : S = []
  · exact ⟨d₀, 0, [], by simp [h0], Or.inl rfl⟩
  · obtain ⟨d, g, S₀, hS', hg, hz⟩ := Rank2.syl_first hS h0
    exact ⟨d, g, S₀, hS', Or.inr ⟨hg, hz⟩⟩

theorem getLast?_append_ne {α : Type*} {l₁ l₂ : List α} (h : l₂ ≠ []) :
    (l₁ ++ l₂).getLast? = l₂.getLast? := List.getLast?_append_of_ne_nil l₁ h

theorem compl_spell (s : Final5.Stage3 m n 12 1) (hn : 449 ≤ n) {q v v' Q' : Wd m}
    {d₁ : Fin m × Bool} {h : ℕ} (hq : q ∈ (ctxR s.val).Root) (fp : FracPower q v)
    (nv : FreeGroup.IsReduced v) (hv : v = v' ++ (Q' ++ List.replicate h d₁))
    (hQ' : 12 ≤ Q'.length) (hQz : ∀ z ∈ Q'.getLast?, z.1 ≠ d₁.1) :
    ∃ c₁ f Vt, 1 ≤ f ∧ f ≤ 11 ∧
      v = List.replicate f c₁ ++ (Vt ++ Q'.drop 11) ++ List.replicate h d₁ ∧
      (∀ z ∈ (Vt ++ Q'.drop 11).head?, z.1 ≠ c₁.1) ∧
      (∀ z ∈ (Vt ++ Q'.drop 11).getLast?, z.1 ≠ d₁.1) ∧ Vt ++ Q'.drop 11 ≠ [] := by
  have hZ : v = (v' ++ Q') ++ List.replicate h d₁ := by rw [hv, List.append_assoc]
  have nZ : FreeGroup.IsReduced (v' ++ Q') :=
    FreeGroup.IsReduced.infix nv ⟨[], List.replicate h d₁, by rw [hZ]; simp⟩
  have Zne : v' ++ Q' ≠ [] := by
    intro e
    have := congrArg List.length e
    simp only [List.length_append, List.length_nil] at this
    omega
  obtain ⟨c₁, f, V, hZV, hf, hhead⟩ := Rank2.syl_first nZ Zne
  have hf11 : f ≤ 11 := (line_run_lengths s hn hq fp (show List.replicate f c₁ <:+: v from
    ⟨[], V ++ List.replicate h d₁, by rw [hZ, hZV]; simp [List.append_assoc]⟩)).1
  have hVd : V = (v' ++ Q').drop f := by
    rw [hZV]; simpa using (List.drop_left (List.replicate f c₁) V).symm
  have hsplit : v' ++ Q' = (v' ++ Q'.take 11) ++ Q'.drop 11 := by
    rw [List.append_assoc, List.take_append_drop]
  have hVe : V = (v' ++ Q'.take 11).drop f ++ Q'.drop 11 := by
    rw [hVd, hsplit, List.drop_append_of_le_length (by simp; omega)]
  have dne : Q'.drop 11 ≠ [] := by
    intro e
    have := congrArg List.length e
    simp only [List.length_drop, List.length_nil] at this
    omega
  refine ⟨c₁, f, (v' ++ Q'.take 11).drop f, hf, hf11, ?_, ?_, ?_, ?_⟩
  · rw [hZ, hZV, hVe]
  · rw [← hVe]; exact hhead
  · rw [getLast?_append_ne dne]
    have : Q'.getLast? = (Q'.drop 11).getLast? := by
      conv_lhs => rw [← List.take_append_drop 11 Q']
      exact getLast?_append_ne dne
    rw [← this]
    exact hQz
  · intro e
    exact dne (List.append_eq_nil_iff.mp e).2

theorem hat_data {α : Type*} {C : RankCtx α} {P u S P' w S' : List α}
    (H : C.HatOcc P u S P' w S') : (∃ a v, a ∈ C.Root ∧ C.IsCompl a u v) ∧ C.MaxOcc P' w S' := by
  obtain ⟨a, v, _, _, _, _, _, _, _, _, _, _, _, ha, hv, -, -, -, -, hM⟩ := H
  exact ⟨⟨a, v, ha, hv⟩, hM⟩

theorem hatSplitW_proved (odd : n % 2 = 1) (hn : 449 ≤ n) : HatSplitW m n := by
  intro s P₀ P₁ x₀ x₁ K R₀ R₁ b₀ b₁ A₀₀ A₀₁ A₁₀ A₁₁ M₀₀ M₀₁ M₁₀ M₁₁ hb₀ hfb₀ hK₀ hμ₀ hb₁ hfb₁
    hK₁ hμ₁ Q₀₀ w₀₀ U₀₀ Q₀₁ w₀₁ U₀₁ Q₁₀ w₁₀ U₁₀ Q₁₁ w₁₁ U₁₁ H₀₀ H₀₁ H₁₀ H₁₁
  classical
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have hcan1 : ∀ X, s.val.can 1 X = can1 n X := s.property.2.2 rfl
  have hC : (ctxR s.val).Axioms := (hyps s.val (by omega) (by omega) (by omega)).1
  have hn3 : 3 ≤ n := by omega
  have eτ := ctxR_τ s.val
  have eS := ctxR_S s.val
  have eN := ctxR_n s.val
  obtain ⟨⟨a₀, v₀, ha₀, hv₀⟩, MM₀₀⟩ := hat_data H₀₀
  obtain ⟨-, MM₀₁⟩ := hat_data H₀₁
  obtain ⟨⟨a₁, v₁, ha₁, hv₁⟩, MM₁₀⟩ := hat_data H₁₀
  obtain ⟨-, MM₁₁⟩ := hat_data H₁₁
  have h1₀ : ((ctxR s.val).τ + 1) * b₀.length ≤ (x₀ ++ K).length :=
    le_trans hK₀ (by simp)
  have h1₁ : ((ctxR s.val).τ + 1) * b₁.length ≤ (x₁ ++ K).length :=
    le_trans hK₁ (by simp)
  have fK₀ : FracPower b₀ K := S47.frac_sub hfb₀ (List.suffix_append x₀ K).isInfix
  have fK₁ : FracPower b₁ K := S47.frac_sub hfb₁ (List.suffix_append x₁ K).isInfix
  have lb : b₁.length = b₀.length := hC.root_length_eq hb₀ hb₁ fK₀ fK₁ hK₀
  have la₀ : a₀.length = b₀.length :=
    hC.root_length_eq hb₀ ha₀ hfb₀ (IsCompl.fracPower hv₀) h1₀
  have la₁ : a₁.length = b₀.length := by
    rw [← lb]; exact hC.root_length_eq hb₁ ha₁ hfb₁ (IsCompl.fracPower hv₁) h1₁
  have hp : 0 < b₀.length := (hC.root_primitive b₀ hb₀).length_pos
  have hK₀' : 13 * b₀.length ≤ K.length := by have := hK₀; rw [eτ] at this; omega
  have hμ₀' : (x₀ ++ K).length + 37 * b₀.length ≤ n * b₀.length := by
    have := hμ₀; rw [eτ, eS, eN] at this; omega
  have hμ₁' : (x₁ ++ K).length + 37 * b₀.length ≤ n * b₀.length := by
    have := hμ₁; rw [eτ, eS, eN, lb] at this; omega
  have line₀ : v₀ ++ FreeGroup.invRev (x₀ ++ K) =
      (List.replicate n (FreeGroup.invRev a₀)).flatten := by
    have r := hv₀.append_winv; rw [ctxR_winv, ctxR_n, ctxR_winv] at r; exact r
  have line₁ : v₁ ++ FreeGroup.invRev (x₁ ++ K) =
      (List.replicate n (FreeGroup.invRev a₁)).flatten := by
    have r := hv₁.append_winv; rw [ctxR_winv, ctxR_n, ctxR_winv] at r; exact r
  have len₀ : (x₀ ++ K).length + v₀.length = n * b₀.length := by
    have := hv₀.length; rw [eN, la₀] at this; exact this
  have len₁ : (x₁ ++ K).length + v₁.length = n * b₀.length := by
    have := hv₁.length; rw [eN, la₁] at this; exact this
  have cs := compl_suffix line₀ line₁ (by rw [la₁, la₀]) (by rw [la₀]; exact hp)
    (by rw [la₀]; omega)
  obtain ⟨v₀', v₁', Q, e₀, e₁, hQl⟩ : ∃ v₀' v₁' Q, v₀ = v₀' ++ Q ∧ v₁ = v₁' ++ Q ∧
      37 * b₀.length ≤ Q.length := by
    rcases cs with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨[], t, v₀, by simp, ht.symm, by omega⟩
    · exact ⟨t, [], v₁, ht.symm, by simp, by omega⟩
  have nv₀ : NF n v₀ := Rank2.compl_nf s.val hT odd (by omega) (by omega) (by omega) ha₀ hv₀
  have nv₁ : NF n v₁ := Rank2.compl_nf s.val hT odd (by omega) (by omega) (by omega) ha₁ hv₁
  have hQred : FreeGroup.IsReduced Q :=
    FreeGroup.IsReduced.infix nv₀.1 (by rw [e₀]; exact (List.suffix_append _ _).isInfix)
  have hQne : Q ≠ [] := by
    intro e; rw [e] at hQl; simp only [List.length_nil] at hQl; omega
  obtain ⟨Q', d₁, h, hQ, hh, hQz⟩ := Rank2.syl_last hQred hQne
  have hq₀ : FreeGroup.invRev a₀ ∈ (ctxR s.val).Root := by
    have := hC.root_inv a₀ ha₀; rw [ctxR_winv] at this; exact this
  have hq₁ : FreeGroup.invRev a₁ ∈ (ctxR s.val).Root := by
    have := hC.root_inv a₁ ha₁; rw [ctxR_winv] at this; exact this
  have fp₀ : FracPower (FreeGroup.invRev a₀) v₀ :=
    ⟨n, (show v₀ <+: (List.replicate n (FreeGroup.invRev a₀)).flatten from ⟨_, line₀⟩).isInfix⟩
  have fp₁ : FracPower (FreeGroup.invRev a₁) v₁ :=
    ⟨n, (show v₁ <+: (List.replicate n (FreeGroup.invRev a₁)).flatten from ⟨_, line₁⟩).isInfix⟩
  have hh11 : h ≤ 11 := (line_run_lengths s hn hq₀ fp₀ (show List.replicate h d₁ <:+: v₀ from
    ⟨v₀' ++ Q', [], by rw [e₀, hQ]; simp [List.append_assoc]⟩)).1
  have hQ'l : 12 ≤ Q'.length := by
    have := congrArg List.length hQ
    simp only [List.length_append, List.length_replicate] at this
    omega
  obtain ⟨c₁₀, f₀, Vt₀, hf₀, hf₀', hvf₀, hV₀h, hV₀l, hV₀ne⟩ :=
    compl_spell s hn hq₀ fp₀ nv₀.1 (by rw [e₀, hQ]) hQ'l hQz
  obtain ⟨c₁₁, f₁, Vt₁, hf₁, hf₁', hvf₁, hV₁h, hV₁l, hV₁ne⟩ :=
    compl_spell s hn hq₁ fp₁ nv₁.1 (by rw [e₁, hQ]) hQ'l hQz
  have nA₀₀ : NF n (P₀ ++ (x₀ ++ K) ++ R₀) := (Rank2.mem_Can_ctxR1 s.val hcan1 odd hn3).mp A₀₀
  have nA₀₁ : NF n (P₀ ++ (x₀ ++ K) ++ R₁) := (Rank2.mem_Can_ctxR1 s.val hcan1 odd hn3).mp A₀₁
  have nA₁₀ : NF n (P₁ ++ (x₁ ++ K) ++ R₀) := (Rank2.mem_Can_ctxR1 s.val hcan1 odd hn3).mp A₁₀
  have rP₀ : FreeGroup.IsReduced P₀ :=
    (nA₀₀.infix (by rw [List.append_assoc]; exact List.infix_append_left)).1
  have rP₁ : FreeGroup.IsReduced P₁ :=
    (nA₁₀.infix (by rw [List.append_assoc]; exact List.infix_append_left)).1
  have rR₀ : FreeGroup.IsReduced R₀ := (nA₀₀.infix List.infix_append_right).1
  have rR₁ : FreeGroup.IsReduced R₁ := (nA₀₁.infix List.infix_append_right).1
  obtain ⟨L₀₀, c₀, e₀', hL₀, hP₀₀⟩ := spell_left rP₀ c₁₀
  obtain ⟨L₀₁, c₁, e₁', hL₁, hP₀₁⟩ := spell_left rP₁ c₁₁
  obtain ⟨dd₀, g₀, S₀₀, hS₀, hS₀₀⟩ := spell_right rR₀ d₁
  obtain ⟨dd₁, g₁, S₀₁, hS₁, hS₀₁⟩ := spell_right rR₁ d₁
  have C₀₀ := hat_cover s odd hn A₀₀ M₀₀ hb₀ hfb₀ h1₀ hμ₀ ha₀ hv₀ H₀₀ hL₀ hP₀₀ hvf₀ hf₀ hh
    ⟨hV₀h, hV₀l, hV₀ne⟩ hS₀ hS₀₀
  have C₀₁ := hat_cover s odd hn A₀₁ M₀₁ hb₀ hfb₀ h1₀ hμ₀ ha₀ hv₀ H₀₁ hL₀ hP₀₀ hvf₀ hf₀ hh
    ⟨hV₀h, hV₀l, hV₀ne⟩ hS₁ hS₀₁
  have C₁₀ := hat_cover s odd hn A₁₀ M₁₀ hb₁ hfb₁ h1₁ hμ₁ ha₁ hv₁ H₁₀ hL₁ hP₀₁ hvf₁ hf₁ hh
    ⟨hV₁h, hV₁l, hV₁ne⟩ hS₀ hS₀₀
  have C₁₁ := hat_cover s odd hn A₁₁ M₁₁ hb₁ hfb₁ h1₁ hμ₁ ha₁ hv₁ H₁₁ hL₁ hP₀₁ hvf₁ hf₁ hh
    ⟨hV₁h, hV₁l, hV₁ne⟩ hS₁ hS₀₁
  have fKc : FracPower (FreeGroup.invRev a₀) (Q'.drop 11) := S47.frac_sub fp₀
    ⟨v₀' ++ Q'.take 11, List.replicate h d₁, by
      rw [e₀, hQ]
      conv_rhs => rw [← List.take_append_drop 11 Q']
      simp [List.append_assoc]⟩
  have hKl : ((ctxR s.val).τ + 1) * (FreeGroup.invRev a₀).length ≤ (Q'.drop 11).length := by
    rw [eτ, FreeGroup.invRev_length, la₀, List.length_drop]
    have := congrArg List.length hQ
    simp only [List.length_append, List.length_replicate] at this
    omega
  refine four hC hq₀ fKc hKl MM₀₀ MM₀₁ MM₁₀ MM₁₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (A₀ := L₀₀ ++ can1 n (List.replicate e₀' c₀ ++ List.replicate f₀ c₁₀) ++ Vt₀)
    (A₁ := L₀₁ ++ can1 n (List.replicate e₁' c₁ ++ List.replicate f₁ c₁₁) ++ Vt₁)
    (B₀ := can1 n (List.replicate h d₁ ++ List.replicate g₀ dd₀) ++ S₀₀)
    (B₁ := can1 n (List.replicate h d₁ ++ List.replicate g₁ dd₁) ++ S₀₁)
  · rw [C₀₀.1]; simp [List.append_assoc]
  · rw [C₀₁.1]; simp [List.append_assoc]
  · rw [C₁₀.1]; simp [List.append_assoc]
  · rw [C₁₁.1]; simp [List.append_assoc]
  · have := C₀₀.2.1; simp only [List.length_append] at this ⊢; omega
  · have := C₀₀.2.2; simp only [List.length_append] at this ⊢; omega
  · have := C₀₁.2.1; simp only [List.length_append] at this ⊢; omega
  · have := C₀₁.2.2; simp only [List.length_append] at this ⊢; omega
  · have := C₁₀.2.1; simp only [List.length_append] at this ⊢; omega
  · have := C₁₀.2.2; simp only [List.length_append] at this ⊢; omega
  · have := C₁₁.2.1; simp only [List.length_append] at this ⊢; omega
  · have := C₁₁.2.2; simp only [List.length_append] at this ⊢; omega

theorem smallAdjRun_proved (odd : n % 2 = 1) (hn : 449 ≤ n) : Sp12V.SmallAdjRun m n :=
  smallAdjRun_of_split odd hn (hatSplitW_proved odd hn)

end BurnsideOdd.Sp12AH
