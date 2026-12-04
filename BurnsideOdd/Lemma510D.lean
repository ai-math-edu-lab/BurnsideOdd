import BurnsideOdd.Lemma510C
import BurnsideOdd.MirrorState

namespace BurnsideOdd

namespace L510

variable {α : Type*} {C : RankCtx α}

open RankR

theorem wordHyp_winv (hC : C.Axioms) (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    {θ : ℕ} {A : List α} (H : C.WordHyp θ A) : C.WordHyp θ (winv C.inv A) := by
  have hww := winv_winv hC.inv_inv
  refine ⟨?_, H.θ_low, ?_, H.S_pos, H.S_le, H.τ_le⟩
  · have := hC.can_mem (winv C.inv A)
    rwa [hcan, hC.can_of_mem A H.can] at this
  · intro P u S a hA hM ha hf hθ
    have hA' : A = winv C.inv S ++ winv C.inv u ++ winv C.inv P := by
      rw [← hww A, hA]
      simp [winv_append, List.append_assoc]
    have := H.semi (winv C.inv S) (winv C.inv u) (winv C.inv P) (winv C.inv a) hA'
      (hC.maxOcc_winv hM) (hC.root_inv a ha) (fracPower_winv C.inv hf)
      (by rw [winv_length, winv_length]; exact hθ)
    rwa [winv_length, winv_length] at this

theorem mirror_iso (K : TC.Std C) (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {θ : ℕ} {A : List α} (H : C.WordHyp θ A) (H' : C.WordHyp θ (winv C.inv A)) :
    SysIso ((TState.ofWord C θ A).sys C).rev ((TState.ofWord C θ (winv C.inv A)).sys C)
      (mirLab C θ A) (mirLab C θ (winv C.inv A)) (winv C.inv) (winv C.inv) := by
  have hww := winv_winv K.ax.inv_inv
  have hM := ofWord_msim K.ax H H'
  have hs := TState.ofWord_invG K.ax H
  have ht := TState.ofWord_invG K.ax H'
  have hnd := TState.ofWord_nodup K.ax H
  have hndt := TState.ofWord_nodup K.ax H'
  have hleft : ∀ a ∈ (TState.ofWord C θ A).labels,
      mirLab C θ (winv C.inv A) (mirLab C θ A a) = a := by
    intro a ha
    obtain ⟨P, u, S, h, hP⟩ := ofWord_label_occ K.ax H ha
    rw [← hP]
    exact mirLab_mirLab K.ax h
  have hinj : ∀ a ∈ (TState.ofWord C θ A).labels, ∀ b ∈ (TState.ofWord C θ A).labels,
      mirLab C θ A a = mirLab C θ A b → a = b := by
    intro a ha b hb e
    rw [← hleft a ha, ← hleft b hb, e]
  refine ⟨hM.labels, fun a ha => hleft a (List.mem_reverse.mp ha), hww, hww,
    fun z => winv_length _ z, ?_⟩
  intro γ hγ a ha z' B
  exact msim_side K hcan htri hs hnd ht hndt hinj hM
    (fun c hc => List.mem_reverse.mp (hγ c hc)) (List.mem_reverse.mp ha) z' B

theorem left712At_of_right (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ} {X : List α} {N₀ : ℕ}
    (hR : S71c.Right712At C θ lam m lo hi (winv C.inv X) N₀) :
    S71c.Left712At C θ lam m lo hi X N₀ := by
  have hC := K.ax
  have hww := winv_winv hC.inv_inv
  intro L M u R Suf H hlong hmeas hreg
  have eA : ∀ L₀ : List α, winv C.inv (L₀ ++ M ++ u ++ R) =
      winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀) := by
    intro L₀
    simp [winv_append, List.append_assoc]
  have Hi : C.WordHyp θ (winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L)) := by
    rw [← eA]; exact wordHyp_winv hC hcan H
  have hlongi : C.LongOcc θ (winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L))
      (winv C.inv R) (winv C.inv u) (winv C.inv M ++ winv C.inv L) := by
    have := longOcc_winv hC hlong
    rw [eA, winv_append] at this
    exact this
  have hmeasi : ∃ a ∈ C.Root, FracPower a (winv C.inv u) ∧
      lo * a.length < 2 * (winv C.inv u).length ∧ 2 * (winv C.inv u).length < hi * a.length := by
    obtain ⟨a, ha, hf, h1, h2⟩ := hmeas
    exact ⟨winv C.inv a, hC.root_inv a ha, fracPower_winv C.inv hf,
      by rw [winv_length, winv_length]; exact h1, by rw [winv_length, winv_length]; exact h2⟩
  have hregi : (winv C.inv R ++ winv C.inv Suf) ++
      (List.replicate N₀ (winv C.inv X)).flatten =
      winv C.inv R ++ winv C.inv u ++ winv C.inv M := by
    have := congrArg (winv C.inv) hreg
    rw [winv_append, winv_append, winv_pow] at this
    rw [List.append_assoc, this, List.append_assoc]
  have hRC := hR _ _ _ _ _ Hi hlongi hmeasi hregi (by simp)
  refine ⟨hlong, hmeas, fun kind seq σ hc h0 => ?_⟩
  have Hw := wordHyp_winv hC hcan H
  have I := mirror_iso K hcan htri H Hw
  set φ := mirLab C θ (L ++ M ++ u ++ R) with hφ
  have hci : (TState.ofWord C θ (winv C.inv R ++ winv C.inv u ++
      (winv C.inv M ++ winv C.inv L))).Cand C lam m kind (seq.map φ) (σ.map φ) := by
    rw [← eA]
    exact TState.cand_sys_iff.mpr (I.cand hc)
  have h0i : (seq.map φ)[0]? = some (winv C.inv R).length := by
    rw [List.getElem?_map, h0, Option.map_some, winv_length, hφ]
    exact congrArg some (mirLab_eq hlong)
  obtain ⟨hin, htr⟩ := hRC.2.2 kind (seq.map φ) (σ.map φ) hci h0i
  have hsl : ∀ i ∈ seq, i ∈ (TState.ofWord C θ (L ++ M ++ u ++ R)).labels :=
    fun i hi => List.mem_reverse.mp (hc.common.consecutive.subset hi)
  have hocc : ∀ i ∈ seq, ∃ Pi ui Si, C.LongOcc θ (L ++ M ++ u ++ R) Pi ui Si ∧
      Pi.length = i ∧ φ i = Si.length ∧
      Si.length + ui.length < (winv C.inv R ++ winv C.inv u ++ winv C.inv M).length := by
    intro i hi
    obtain ⟨Pi, ui, Si, h, hP⟩ := ofWord_label_occ hC H (hsl i hi)
    have hφi : φ i = Si.length := by rw [hφ, ← hP]; exact mirLab_eq h
    obtain ⟨v, S', hv, hlt⟩ := hin (φ i) (List.mem_map_of_mem hi)
    have h' := longOcc_winv hC h
    rw [eA] at h'
    have hlen : (winv C.inv Si).length =
        ((winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L)).take (φ i)).length := by
      rw [List.length_take, winv_length, hφi]
      have := congrArg List.length h'.1
      simp only [List.length_append, winv_length] at this ⊢
      omega
    obtain ⟨-, hvu, -⟩ := RankCtx.maxOcc_eq_of_start h'.1 hv.1 h'.2.1 hv.2.1 hlen
    rw [← hvu, winv_length] at hlt
    exact ⟨Pi, ui, Si, h, hP, hφi, by rw [← hφi]; exact hlt⟩
  refine ⟨fun i hi => ?_, fun L' H' => ?_⟩
  · obtain ⟨Pi, ui, Si, h, hP, -, hlt⟩ := hocc i hi
    have := congrArg List.length h.1
    simp only [List.length_append, winv_length] at this hlt
    omega
  ·
    have Hi' : C.WordHyp θ (winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L')) := by
      rw [← eA]; exact wordHyp_winv hC hcan H'
    have hc'' := htr (winv C.inv L') Hi'
    have Hw' := wordHyp_winv hC hcan H'
    have I' := (mirror_iso K hcan htri H' Hw').symm
    rw [← eA] at hc''
    have hcl := I'.cand (TState.cand_sys_iff.mp hc'')
    have hmap : ∀ i ∈ seq, mirLab C θ (winv C.inv (L' ++ M ++ u ++ R)) (φ i) =
        i + L'.length - L.length := by
      intro i hi
      obtain ⟨Pi, ui, Si, h, hP, hφi, hlt⟩ := hocc i hi
      have h' := longOcc_winv hC h
      rw [eA] at h'
      have h'a : C.LongOcc θ ((winv C.inv R ++ winv C.inv u ++ winv C.inv M) ++ winv C.inv L)
          (winv C.inv Si) (winv C.inv ui) (winv C.inv Pi) := by
        simpa only [List.append_assoc] using h'
      obtain ⟨S'', h₃⟩ := L519.longOcc_common_prefix (R' := winv C.inv L') h'a
        (by rw [winv_length, winv_length]; exact hlt)
      have h'' : C.LongOcc θ (winv C.inv (L' ++ M ++ u ++ R)) (winv C.inv Si) (winv C.inv ui)
          S'' := by
        rw [eA]; simpa only [List.append_assoc] using h₃
      rw [hφi, ← winv_length C.inv Si, mirLab_eq h'']
      have l1 := congrArg List.length h''.1
      have l2 := congrArg List.length h.1
      simp only [List.length_append, winv_length] at l1 l2 hlt
      omega
    have hσseq : ∀ i ∈ σ, i ∈ seq := hc.common.sub
    have e1 : (seq.map φ).map (mirLab C θ (winv C.inv (L' ++ M ++ u ++ R))) =
        seq.map (fun i => i + L'.length - L.length) := by
      rw [List.map_map]
      exact List.map_congr_left (fun i hi => hmap i hi)
    have e2 : (σ.map φ).map (mirLab C θ (winv C.inv (L' ++ M ++ u ++ R))) =
        σ.map (fun i => i + L'.length - L.length) := by
      rw [List.map_map]
      exact List.map_congr_left (fun i hi => hmap i (hσseq i hi))
    rw [e1, e2] at hcl
    exact hcl

end L510

end BurnsideOdd
