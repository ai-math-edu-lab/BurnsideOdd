import BurnsideOdd.Sp12VHat
import BurnsideOdd.Sp12RMirror
import BurnsideOdd.Sp12YJunction
import BurnsideOdd.Lemma510D
import BurnsideOdd.LayLargeF

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12V

open RankCtx RankR Ind S71 S71b S71c GapMid Sp12C Sp12D Sp12X Sp12Y Sp12Z Sp12R Low

variable {m n : ℕ}

theorem mem_of_mem_toggle {ι : Type*} [DecidableEq ι] {a j : ι} {σ : List ι}
    (h : a ∈ toggle j σ) : a = j ∨ a ∈ σ := by
  unfold toggle at h
  split at h
  · exact Or.inr (List.mem_of_mem_erase h)
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem eq_nil_or_single {ι : Type*} {j : ι} :
    ∀ {γ : List ι}, γ.Nodup → (∀ a ∈ γ, a = j) → γ = [] ∨ γ = [j]
  | [], _, _ => Or.inl rfl
  | [a], _, h => Or.inr (by rw [h a (by simp)])
  | a :: b :: l, nd, h => by
    exfalso
    have ha := h a (by simp)
    have hb := h b (by simp)
    exact (List.nodup_cons.mp nd).1 (by rw [ha, ← hb]; simp)

theorem toggle_map' {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {f : ι → κ} {L : List ι}
    (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) {a : ι} (ha : a ∈ L) {l : List ι}
    (hl : ∀ c ∈ l, c ∈ L) : (toggle a l).map f = toggle (f a) (l.map f) := by
  unfold toggle
  by_cases h : a ∈ l
  · have h' : f a ∈ l.map f := List.mem_map_of_mem h
    rw [if_pos h, if_pos h', RankR.erase_map_inj hinj ha l hl]
  · have h' : f a ∉ l.map f := by
      intro hm
      obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
      exact h (hinj b (hl b hb) a ha e ▸ hb)
    rw [if_neg h, if_neg h', List.map_cons]

theorem gap_split {α : Type*} {Y P u S P' u' S' : List α} (h : Y = P ++ u ++ S)
    (h' : Y = P' ++ u' ++ S') (le : P.length + u.length ≤ P'.length) :
    P' = P ++ u ++ S71d.seg Y (P.length + u.length) P'.length ∧
      S = S71d.seg Y (P.length + u.length) P'.length ++ u' ++ S' := by
  have t' : Y.take P'.length = P' := by rw [h', List.append_assoc, List.take_left]
  have pre : P ++ u <+: P' :=
    List.prefix_of_prefix_length_le ⟨S, h.symm⟩ ⟨u' ++ S', by rw [h', List.append_assoc]⟩
      (by simpa using le)
  obtain ⟨G, hG⟩ := pre
  have hseg : S71d.seg Y (P.length + u.length) P'.length = G := by
    unfold S71d.seg
    rw [t', ← hG, show P.length + u.length = (P ++ u).length by simp, List.drop_left]
  rw [hseg]
  refine ⟨hG.symm, ?_⟩
  have : P ++ u ++ S = P ++ u ++ (G ++ u' ++ S') := by
    rw [← h, h', ← hG]; simp [List.append_assoc]
  exact List.append_cancel_left this

theorem signedJoin_head {c d : Fin m × Bool} {e f : ℕ} (he : 1 ≤ e) (hlt : e + f < n) :
    ∃ c' Z, c'.1 = c.1 ∧ signedJoin n c e d f = c' :: Z := by
  obtain ⟨k, hk⟩ : ∃ k, e + f = k + 1 := ⟨e + f - 1, by omega⟩
  obtain ⟨k', hk'⟩ : ∃ k', n - (e + f) = k' + 1 := ⟨n - (e + f) - 1, by omega⟩
  unfold signedJoin
  split
  · split
    · rw [hk, List.replicate_succ]; exact ⟨c, _, rfl, rfl⟩
    · rw [hk', List.replicate_succ]; exact ⟨li c, _, rfl, rfl⟩
  · obtain ⟨e₀, rfl⟩ : ∃ e₀, e = e₀ + 1 := ⟨e - 1, by omega⟩
    rw [List.replicate_succ, List.cons_append]; exact ⟨c, _, rfl, rfl⟩

theorem step_succ_occ (s : Final5.Stage3 m n 12 1) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {Y : Wd m} (H : (ctxR s.val).WordHyp 63 Y)
    {c c' : ℕ} {P x k y S b P' x' k' y' S' b' : Wd m}
    (ho : (TState.ofWord (ctxR s.val) 63 Y).Occ (ctxR s.val) c P x k y S b)
    (ho' : (TState.ofWord (ctxR s.val) 63 Y).Occ (ctxR s.val) c' P' x' k' y' S' b')
    (gap : ¬ P719a.Lr (S71d.seg Y (P.length + (x ++ k ++ y).length) c')) :
    ∃ (x0 y0 : Fin m × Bool) (g : ℕ) (N : Wd m), 1 ≤ g ∧ y0.1 ≠ x0.1 ∧
      S = List.replicate g x0 ++ y0 :: N ∧
      ∀ P₁ x₁ k₁ y₁ S₁ b₁,
        ((TState.ofWord (ctxR s.val) 63 Y).step (ctxR s.val) c').Occ (ctxR s.val) c P₁ x₁ k₁ y₁ S₁ b₁ →
        P₁ = P ∧ x₁ ++ k₁ ++ y₁ = x ++ k ++ y ∧
          ∃ y0' Z, y0'.1 = y0.1 ∧ S₁ = List.replicate g x0 ++ y0' :: Z := by
  classical
  have K := ctxR_std s.val (by decide) (by omega)
  have hcan1 : ∀ X, s.val.can 1 X = can1 n X := s.property.2.2 rfl
  have hs := TState.ofWord_invG K.ax H
  have hnd := TState.ofWord_nodup K.ax H
  have ord := TState.ofWord_sorted K.ax H
  obtain ⟨pz, long⟩ := TState.ofWord_occ K.ax H ho
  obtain ⟨pz', long'⟩ := TState.ofWord_occ K.ax H ho'
  have nY : NF n Y := (Rank2.mem_Can_ctxR1 s.val hcan1 odd (by omega)).mp H.can
  have hlt : P.length + (x ++ k ++ y).length < c' := by
    by_contra hge
    push_neg at hge
    exact gap (by rw [GapMid.seg_empty Y hge]; exact P719a.lr_nil)
  obtain ⟨eP', eS⟩ := gap_split long.1 long'.1 (by rw [pz']; omega)
  rw [pz'] at eP' eS
  obtain ⟨G, hG⟩ : ∃ G, G = S71d.seg Y (P.length + (x ++ k ++ y).length) c' := ⟨_, rfl⟩
  rw [← hG] at eP' eS gap
  have nG : FreeGroup.IsReduced G := FreeGroup.IsReduced.infix nY.1
    ⟨P ++ (x ++ k ++ y), x' ++ k' ++ y' ++ S', by rw [long'.1, eP']; simp [List.append_assoc]⟩
  obtain ⟨g, x0, y0, N, hg, hxy, hGN⟩ := syll_split nG gap
  have hSform : S = List.replicate g x0 ++ y0 :: (N ++ (x' ++ k' ++ y') ++ S') := by
    rw [eS, hGN]; simp
  refine ⟨x0, y0, g, N ++ (x' ++ k' ++ y') ++ S', hg, hxy, hSform, ?_⟩
  obtain ⟨hM', hb', hfb', -⟩ := occAux_data _ _ _ ho'
  have hμ := Blk.mu_run K.ax K.S1 K.Sle K.τS hs hnd (TState.ofWord_bounded K.ax H) ho'
    (σ := []) List.nodup_nil (by simp) ho'
  rw [ctxR_S, ctxR_τ, ctxR_n] at hμ
  have hbl' := (K.ax.root_primitive b' hb').length_pos
  obtain ⟨a', ha', hal', v', hv'⟩ := K.ax.exists_compl hb' hfb' (by rw [ctxR_n]; nlinarith)
  have hvlen := hv'.length
  rw [ctxR_n] at hvlen
  have hw := TState.step_word_of_occ K.ax K.S1 K.Sle K.τS _ hs ho' ha' hv'
  obtain ⟨L₀, V, S₀, c₀, c₁, d₁, d, e, f, h, g₂, hL, -, -, hf, -, hf11, -, -, -, hcan, -⟩ :=
    signed_turn s odd hn ha' (by rw [← long'.1]; exact nY) hM' hv' (by rw [hal']; nlinarith)
      (by rw [hal'] at hvlen; nlinarith)
  have hnew : ∃ y0' Z, y0'.1 = y0.1 ∧
      ((TState.ofWord (ctxR s.val) 63 Y).step (ctxR s.val) c').word =
        P ++ (x ++ k ++ y) ++ (List.replicate g x0 ++ y0' :: Z) := by
    rw [hw, hcan]
    have hP'1 : P' = (P ++ (x ++ k ++ y) ++ List.replicate g x0) ++ y0 :: N := by
      rw [eP', hGN]; simp [List.append_assoc]
    have heinf : List.replicate e c₀ <:+: Y :=
      ⟨L₀, x' ++ k' ++ y' ++ S', by rw [long'.1, hL]; simp [List.append_assoc]⟩
    have he2 := nY.2 c₀ e heinf
    rw [hP'1] at hL
    have alt : (L₀ = P ++ (x ++ k ++ y) ++ List.replicate g x0 ∧ List.replicate e c₀ = y0 :: N) ∨
        ∃ c'', L₀ = P ++ (x ++ k ++ y) ++ List.replicate g x0 ++ y0 :: c'' := by
      rcases List.append_eq_append_iff.mp hL.symm with ⟨a₁, hQ, hR⟩ | ⟨c₂, hQ, hR⟩
      · rcases List.eq_nil_or_concat a₁ with rfl | ⟨a₂, l, rfl⟩
        · left
          simp only [List.append_nil, List.nil_append] at hQ hR
          exact ⟨hQ.symm, hR⟩
        · exfalso
          have hlx : l = x0 := by
            obtain ⟨g₀, rfl⟩ : ∃ g₀, g = g₀ + 1 := ⟨g - 1, by omega⟩
            have e1 := congrArg List.getLast? hQ
            rw [List.replicate_succ', ← List.append_assoc, List.getLast?_append, List.getLast?_append]
              at e1
            simpa using e1.symm
          have hl : l ∈ List.replicate e c₀ := by rw [hR]; simp
          have hy : y0 ∈ List.replicate e c₀ := by rw [hR]; simp
          rw [List.eq_of_mem_replicate hl] at hlx
          rw [List.eq_of_mem_replicate hy] at hxy
          exact hxy (by rw [hlx])
      · rcases c₂ with _ | ⟨c₃, c''⟩
        · left
          simp only [List.append_nil, List.nil_append] at hQ hR
          exact ⟨hQ, hR.symm⟩
        · right
          simp only [List.cons_append, List.cons.injEq] at hR
          refine ⟨c'', ?_⟩
          rw [hQ, ← hR.1]
    rcases alt with ⟨e1, e2⟩ | ⟨c'', e1⟩
    · have he : 1 ≤ e := by
        have := congrArg List.length e2
        simp only [List.length_replicate, List.length_cons] at this
        omega
      have hc0 : c₀ = y0 := (List.eq_of_mem_replicate (show y0 ∈ List.replicate e c₀ by
        rw [e2]; simp)).symm
      obtain ⟨y0', Z, hy0', hsj⟩ := signedJoin_head (n := n) (c := c₀) (d := c₁) (f := f) he
        (by omega)
      refine ⟨y0', Z ++ V ++ signedJoin n d₁ h d g₂ ++ S₀, by rw [hy0', hc0], ?_⟩
      rw [e1, hsj]
      simp [List.append_assoc]
    · refine ⟨y0, c'' ++ signedJoin n c₀ e c₁ f ++ V ++ signedJoin n d₁ h d g₂ ++ S₀, rfl, ?_⟩
      rw [e1]
      simp [List.append_assoc]
  have hc := occAux_mem _ _ _ ho
  have hc' := occAux_mem _ _ _ ho'
  have hbef : Before c c' (TState.ofWord (ctxR s.val) 63 Y).labels :=
    (L510.before_iff_lt _ ord hc hc').mpr (by simp only [List.length_append] at hlt; omega)
  obtain ⟨y₂, S₂, b₂, ho₂, -⟩ := TC.occ_step_keep_left K hs hnd hbef ho
  obtain ⟨y0', Z, hy0', hword⟩ := hnew
  have hw₂ := TState.occ_word ho₂
  obtain ⟨hM₂, hb₂, hfb₂, hkb₂⟩ := occAux_data _ _ _ ho₂
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨g₀, rfl⟩ : ∃ g₀, g = g₀ + 1 := ⟨g - 1, by omega⟩
  have hM₁ : (ctxR s.val).MaxOcc P (x ++ k ++ y)
      ([x0] ++ (List.replicate g₀ x0 ++ y0 :: (N ++ (x' ++ k' ++ y') ++ S'))) := by
    rw [hSform] at hM
    simpa [List.replicate_succ] using hM
  have hM₀ := hM₁.change_right (Q := List.replicate g₀ x0 ++ y0' :: Z) (by simp)
  have hss := TC.same_start K.ax
    (show P ++ (x ++ k ++ y) ++ ([x0] ++ (List.replicate g₀ x0 ++ y0' :: Z)) =
      P ++ (x ++ k ++ y₂) ++ S₂ by
        rw [← hw₂, hword]; simp [List.replicate_succ])
    hM₀ hM₂ hb (fracPower_core hfb) hkb hb₂ (fracPower_core hfb₂) hkb₂
  intro P₁ x₁ k₁ y₁ S₁ b₁ h₁
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := TState.occ_unique K.ax h₁ ho₂
  rw [e1, e2, e3, e4, e5]
  refine ⟨rfl, hss.1.symm, y0', Z, hy0', ?_⟩
  rw [← hss.2]
  simp [List.replicate_succ]

theorem side_succ_inert (s : Final5.Stage3 m n 12 1) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {Y : Wd m} (H : (ctxR s.val).WordHyp 63 Y)
    {c c' : ℕ} {P x k y S b P' x' k' y' S' b' : Wd m}
    (ho : (TState.ofWord (ctxR s.val) 63 Y).Occ (ctxR s.val) c P x k y S b)
    (ho' : (TState.ofWord (ctxR s.val) 63 Y).Occ (ctxR s.val) c' P' x' k' y' S' b')
    (gap : ¬ P719a.Lr (S71d.seg Y (P.length + (x ++ k ++ y).length) c'))
    {ρ : List ℕ} (nd : ρ.Nodup) (hρ : ∀ a ∈ ρ, a = c ∨ a = c')
    {z z' : Wd m} {B B' : ℕ}
    (h₁ : (TState.ofWord (ctxR s.val) 63 Y).Side (ctxR s.val) ρ c z B)
    (h₂ : (TState.ofWord (ctxR s.val) 63 Y).Side (ctxR s.val) (toggle c' ρ) c z' B') :
    z = z' := by
  classical
  have K := ctxR_std s.val (by decide) (by omega)
  have hT := s.property.1
  have hcan1 : ∀ X, s.val.can 1 X = can1 n X := s.property.2.2 rfl
  have hs := TState.ofWord_invG K.ax H
  have hnd := TState.ofWord_nodup K.ax H
  obtain ⟨pz, -⟩ := TState.ofWord_occ K.ax H ho
  have hlt : P.length + (x ++ k ++ y).length < c' := by
    by_contra hge
    push_neg at hge
    exact gap (by rw [GapMid.seg_empty Y hge]; exact P719a.lr_nil)
  have hcc : c ≠ c' := by
    intro e
    simp only [List.length_append] at hlt
    omega
  obtain ⟨x0, y0, g, N, hg, hxy, hSf, hstep⟩ := step_succ_occ s odd hn H ho ho' gap
  have form : ∀ γ : List ℕ, γ.Nodup → (∀ a ∈ γ, a = c') → ∀ P₁ x₁ k₁ y₁ S₁ b₁,
      ((TState.ofWord (ctxR s.val) 63 Y).run (ctxR s.val) γ).Occ (ctxR s.val) c P₁ x₁ k₁ y₁ S₁ b₁ →
      P₁ = P ∧ x₁ ++ k₁ ++ y₁ = x ++ k ++ y ∧
        ∃ y0' Z, y0'.1 = y0.1 ∧ S₁ = List.replicate g x0 ++ y0' :: Z := by
    intro γ hγ hγc P₁ x₁ k₁ y₁ S₁ b₁ h
    rcases eq_nil_or_single hγ hγc with rfl | rfl
    · obtain ⟨e1, e2, e3, e4, e5, -⟩ := TState.occ_unique K.ax (s := TState.ofWord (ctxR s.val) 63 Y) h ho
      rw [e1, e2, e3, e4, e5]
      exact ⟨rfl, rfl, y0, N, rfl, hSf⟩
    · exact hstep P₁ x₁ k₁ y₁ S₁ b₁ h
  obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  have h1 : ((ctxR s.val).τ + 1) * b.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]; omega
  have hμ := Blk.mu_run K.ax K.S1 K.Sle K.τS hs hnd (TState.ofWord_bounded K.ax H) ho
    (σ := []) List.nodup_nil (by simp) ho
  have hγ₁ : ∀ σ : List ℕ, σ.Nodup → (∀ a ∈ σ, a = c ∨ a = c') →
      (σ.erase c).Nodup ∧ ∀ a ∈ σ.erase c, a = c' := by
    intro σ hσ hσc
    refine ⟨hσ.erase c, fun a ha => ?_⟩
    obtain ⟨hac, ha'⟩ := (List.Nodup.mem_erase_iff hσ).mp ha
    exact (hσc a ha').resolve_left hac
  have hρ₂ : ∀ a ∈ toggle c' ρ, a = c ∨ a = c' := fun a ha =>
    (mem_of_mem_toggle ha).elim Or.inr (hρ a)
  have nd₂ : (toggle c' ρ).Nodup := toggle_nodup nd
  by_cases hcρ : c ∈ ρ
  · have hcρ₂ : c ∈ toggle c' ρ := (mem_toggle_of_ne hcc).mpr hcρ
    rw [TState.side_of_mem hcρ] at h₁
    rw [TState.side_of_mem hcρ₂] at h₂
    obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, Q₁, T₁, o₁, H₁, -⟩ := h₁
    obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, Q₂, T₂, o₂, H₂, -⟩ := h₂
    obtain ⟨n₁, e₁⟩ := hγ₁ ρ nd hρ
    obtain ⟨n₂, e₂⟩ := hγ₁ _ nd₂ hρ₂
    obtain ⟨eP₁, eu₁, y01, Z₁, hy01, eS₁⟩ := form _ n₁ e₁ _ _ _ _ _ _ o₁
    obtain ⟨eP₂, eu₂, y02, Z₂, hy02, eS₂⟩ := form _ n₂ e₂ _ _ _ _ _ _ o₂
    have hA₁ := (TState.invG_run K.ax K.S1 K.Sle K.τS (ρ.erase c) _ hs).1
    rw [TState.occ_word o₁, eP₁, eu₁, eS₁] at hA₁
    have hA₂ := (TState.invG_run K.ax K.S1 K.Sle K.τS ((toggle c' ρ).erase c) _ hs).1
    rw [TState.occ_word o₂, eP₂, eu₂, eS₂] at hA₂
    obtain ⟨hM₁, -⟩ := occAux_data _ _ _ o₁
    rw [eP₁, eu₁, eS₁] at hM₁ H₁
    rw [eP₂, eu₂, eS₂] at H₂
    exact (hat_local_right_syll2 s.val hT hcan1 odd hn hg (by rw [hy01]; exact hxy)
      (by rw [hy02]; exact hxy) hA₁ hA₂ hM₁ hb hfb h1 hμ H₁ H₂).symm
  · have hcρ₂ : c ∉ toggle c' ρ := fun hm => hcρ ((mem_toggle_of_ne hcc).mp hm)
    rw [TState.side_of_not_mem hcρ] at h₁
    rw [TState.side_of_not_mem hcρ₂] at h₂
    obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, o₁, rfl, -⟩ := h₁
    obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, o₂, rfl, -⟩ := h₂
    have e₁ : ∀ a ∈ ρ, a = c' := fun a ha =>
      (hρ a ha).resolve_left (fun e => hcρ (e ▸ ha))
    have e₂ : ∀ a ∈ toggle c' ρ, a = c' := fun a ha =>
      (hρ₂ a ha).resolve_left (fun e => hcρ₂ (e ▸ ha))
    rw [(form _ nd e₁ _ _ _ _ _ _ o₁).2.1, (form _ nd₂ e₂ _ _ _ _ _ _ o₂).2.1]

theorem side_pred_inert (s : Final5.Stage3 m n 12 1) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {Y : Wd m} (H : (ctxR s.val).WordHyp 63 Y)
    {c c' : ℕ} {P x k y S b P' x' k' y' S' b' : Wd m}
    (ho : (TState.ofWord (ctxR s.val) 63 Y).Occ (ctxR s.val) c P x k y S b)
    (ho' : (TState.ofWord (ctxR s.val) 63 Y).Occ (ctxR s.val) c' P' x' k' y' S' b')
    (gap : ¬ P719a.Lr (S71d.seg Y (P.length + (x ++ k ++ y).length) c'))
    {ρ : List ℕ} (nd : ρ.Nodup) (hρ : ∀ a ∈ ρ, a = c ∨ a = c')
    {z z' : Wd m} {B B' : ℕ}
    (h₁ : (TState.ofWord (ctxR s.val) 63 Y).Side (ctxR s.val) ρ c' z B)
    (h₂ : (TState.ofWord (ctxR s.val) 63 Y).Side (ctxR s.val) (toggle c ρ) c' z' B') :
    z = z' := by
  classical
  have K := ctxR_std s.val (by decide) (by omega)
  have hcan := ctxR_can_winv s.val
  have htri := ctxR_tri_winv s.val
  have H' := L510.wordHyp_winv K.ax hcan H
  have hww := winv_winv K.ax.inv_inv
  have hs := TState.ofWord_invG K.ax H
  have hnd := TState.ofWord_nodup K.ax H
  have ht := TState.ofWord_invG K.ax H'
  have hndt := TState.ofWord_nodup K.ax H'
  have hM := ofWord_msim K.ax H H'
  have hleft : ∀ a ∈ (TState.ofWord (ctxR s.val) 63 Y).labels,
      mirLab (ctxR s.val) 63 (winv (ctxR s.val).inv Y) (mirLab (ctxR s.val) 63 Y a) = a := by
    intro a ha
    obtain ⟨P₀, u₀, S₀, h₀, hP₀⟩ := ofWord_label_occ K.ax H ha
    rw [← hP₀]
    exact mirLab_mirLab K.ax h₀
  have hinj : ∀ a ∈ (TState.ofWord (ctxR s.val) 63 Y).labels,
      ∀ b ∈ (TState.ofWord (ctxR s.val) 63 Y).labels,
      mirLab (ctxR s.val) 63 Y a = mirLab (ctxR s.val) 63 Y b → a = b := by
    intro a ha b hb e
    rw [← hleft a ha, ← hleft b hb, e]
  obtain ⟨pz, long⟩ := TState.ofWord_occ K.ax H ho
  obtain ⟨pz', long'⟩ := TState.ofWord_occ K.ax H ho'
  have hc := occAux_mem _ _ _ ho
  have hc' := occAux_mem _ _ _ ho'
  have hρL : ∀ a ∈ ρ, a ∈ (TState.ofWord (ctxR s.val) 63 Y).labels := by
    intro a ha
    rcases hρ a ha with rfl | rfl <;> assumption
  have hρL₂ : ∀ a ∈ toggle c ρ, a ∈ (TState.ofWord (ctxR s.val) 63 Y).labels := by
    intro a ha
    rcases mem_of_mem_toggle ha with rfl | ha
    · exact hc
    · exact hρL a ha
  have t₁ := (msim_side K hcan htri hs hnd ht hndt hinj hM hρL hc'
    (winv (ctxR s.val).inv z) B).mpr ⟨z, h₁, rfl⟩
  have t₂ := (msim_side K hcan htri hs hnd ht hndt hinj hM hρL₂ hc'
    (winv (ctxR s.val).inv z') B').mpr ⟨z', h₂, rfl⟩
  rw [toggle_map' hinj hc hρL] at t₂
  obtain ⟨-, xa, ka, ya, ca, oa, ea⟩ := ofWord_mirOcc K.ax H H' ho'
  obtain ⟨-, xb, kb, yb, cb, ob, -⟩ := ofWord_mirOcc K.ax H H' ho
  have lY := congrArg List.length long.1
  have lY' := congrArg List.length long'.1
  simp only [List.length_append] at lY lY'
  have hlt : P.length + (x ++ k ++ y).length < c' := by
    by_contra hge
    push_neg at hge
    exact gap (by rw [GapMid.seg_empty Y hge]; exact P719a.lr_nil)
  simp only [List.length_append] at hlt
  have gap' : ¬ P719a.Lr (S71d.seg (winv (ctxR s.val).inv Y)
      ((winv (ctxR s.val).inv S').length + (xa ++ ka ++ ya).length)
      (mirLab (ctxR s.val) 63 Y c)) := by
    rw [ea, ← pz, mirLab_eq long, winv_length, winv_length,
      LayLarge.seg_winv _ Y (by simp only [List.length_append]; omega) (by omega)]
    intro hl
    apply gap
    have hl' := lr_of_winv K.ax.inv_inv hl
    have e1 : Y.length - S.length = P.length + (x ++ k ++ y).length := by
      simp only [List.length_append]; omega
    have e2 : Y.length - (S'.length + (x' ++ k' ++ y').length) = c' := by
      simp only [List.length_append]; omega
    rw [e1, e2] at hl'
    exact hl'
  have nd' : (ρ.map (mirLab (ctxR s.val) 63 Y)).Nodup :=
    List.Nodup.map_on (fun a ha b hb e => hinj a (hρL a ha) b (hρL b hb) e) nd
  have hρ' : ∀ a ∈ ρ.map (mirLab (ctxR s.val) 63 Y),
      a = mirLab (ctxR s.val) 63 Y c' ∨ a = mirLab (ctxR s.val) 63 Y c := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    rcases hρ b hb with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have e := side_succ_inert s odd hn H' oa ob gap' nd' hρ' t₁ t₂
  have e' := congrArg (winv (ctxR s.val).inv) e
  rwa [hww, hww] at e'

theorem gapIso (odd : n % 2 = 1) (hn : 449 ≤ n) : GapIso m n := by
  intro s Y H c c' v ov su gap hE
  classical
  have K := ctxR_std s.val (by decide) (by omega)
  obtain ⟨P, x, k, y, S, b, ho⟩ :=
    TState.occ_exists (TState.ofWord_invG K.ax H) (ov.mem_labels K.ax H)
  obtain ⟨P', x', k', y', S', b', ho'⟩ :=
    TState.occ_exists (TState.ofWord_invG K.ax H) (succOf_mem _ su)
  obtain ⟨pz, long⟩ := TState.ofWord_occ K.ax H ho
  have hv : v = x ++ k ++ y := OccAt.unique ov ⟨P, S, long, pz⟩
  have gap' : ¬ P719a.Lr (S71d.seg Y (P.length + (x ++ k ++ y).length) c') := by
    rw [pz, ← hv]; exact gap
  obtain ⟨ρ, nd, hρ, hA | hB⟩ := hE
  · obtain ⟨z, z', B, B', h₁, h₂, ne⟩ := hA
    exact ne (side_pred_inert s odd hn H ho ho' gap' nd hρ h₁ h₂)
  · obtain ⟨z, z', B, B', h₁, h₂, ne⟩ := hB
    exact ne (side_succ_inert s odd hn H ho ho' gap' nd hρ h₁ h₂)

theorem rankTwoProduct_of_strictLarge (odd : n % 2 = 1) (hn : 449 ≤ n) (sl : StrictLarge m n) :
    RankTwoProduct m n 12 :=
  rankTwoProduct_of_gapIso odd hn (gapIso odd hn) sl

end BurnsideOdd.Sp12V
