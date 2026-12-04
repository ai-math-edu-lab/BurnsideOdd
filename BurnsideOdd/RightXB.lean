import BurnsideOdd.RightX
import BurnsideOdd.Loc4C

namespace BurnsideOdd.RightX

open RankCtx RankR S71 S71b S71c L510 TwoPowY
variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A : List α}

private theorem side_of_pair (K : TC.Std C) (hθ : 4*C.S+C.τ+2 ≤ θ) (H : C.WordHyp θ A)
    {P u S Q v R G J : List α} (hu : C.LongOcc θ A P u S) (hv : C.LongOcc θ A Q v R)
    (hq : succOf P.length (TState.ofWord C θ A).labels = some Q.length)
    (hG : C.Sep G) (hJ : C.Sep J) (gap : S = (G ++ J) ++ (v ++ R))
    {ρ : List ℕ} (hn : ρ.Nodup) (sub : ∀ c ∈ ρ, c = P.length ∨ c = Q.length)
    {z z' : List α} {B B' : ℕ} (hz : (TState.ofWord C θ A).Side C ρ P.length z B)
    (hz' : (TState.ofWord C θ A).Side C (toggle Q.length ρ) P.length z' B') : z = z' := by
  let s := TState.ofWord C θ A
  have hs := TState.ofWord_invG K.ax H
  have nd := TState.ofWord_nodup K.ax H
  have bd := TState.ofWord_bounded K.ax H
  have pi := succOf_mem_self _ hq
  have qi := succOf_mem _ hq
  have ne := succOf_ne _ nd hq
  obtain ⟨_, x,k,y,b,eu,ho⟩ := TState.ofWord_occ_of_long K.ax H hu
  obtain ⟨_, xf,kf,yf,bf,ev,hf⟩ := TState.ofWord_occ_of_long K.ax H hv
  rw [ev] at gap
  by_cases hi : P.length ∈ ρ
  · obtain ⟨c,hc,hfc,hl⟩ := hu.2.2
    obtain ⟨_,hb,hfb,hkb⟩ := occAux_data _ _ _ ho
    have eb := K.ax.root_length_eq hb hc hfb (eu ▸ hfc)
      (by simp only [List.length_append]; omega)
    have hat := hatSep_initial K hs nd bd hq ho hf hG hJ gap
      (by rw [← eu, ← eb]; exact (Nat.mul_le_mul_right _ hθ).trans hl)
    obtain ⟨z₀,b₀,hz₀⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS hs nd bd pi
      (List.nodup_singleton P.length)
    have both : ([Q.length,P.length] : List ℕ).Nodup := by simp [Ne.symm ne]
    have μ := bd _ pi _ _ _ _ _ _ ho
    obtain ⟨w₁,d₁,bothSide⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS hs nd bd pi both
    have fixed : ∀ {γ : List ℕ} {w : List α} {d : ℕ}, γ.Nodup → P.length ∈ γ →
        (∀ j ∈ γ, j = P.length ∨ j = Q.length) → s.Side C γ P.length w d → w = z₀ := by
      intro γ w d ng pg sg side
      by_cases qg : Q.length ∈ γ
      · have perm : γ.Perm [Q.length,P.length] := (List.perm_ext_iff_of_nodup ng both).mpr (by
          intro j; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind)
        have sw := (TState.side_perm K.ax K.S1 K.Sle K.τS hs perm ng).mp side
        exact (TwoPowY.side_canon_exact K.ax K.S1 K.Sle K.τS _ hs nd hq ho μ
          (σ₀ := []) .nil (by simp) (by simp) hat hz₀ sw).1
      · have perm : γ.Perm [P.length] := (List.perm_ext_iff_of_nodup ng (List.nodup_singleton _)).mpr (by
          intro j; simp only [List.mem_singleton]; grind)
        have sw := (TState.side_perm K.ax K.S1 K.Sle K.τS hs perm ng).mp side
        have cmp := fun {w d} (h : s.Side C [P.length] P.length w d) =>
          (side_canon_exact K.ax K.S1 K.Sle K.τS _ hs nd hq ho μ
            (σ₀ := []) .nil (by simp) (by simp) hat h bothSide).1
        exact (cmp sw).symm.trans (cmp hz₀)
    exact (fixed hn hi sub hz).trans (fixed (toggle_nodup hn) ((mem_toggle_of_ne ne).mpr hi)
      (fun j hj => (mem_of_mem_toggle hj).elim Or.inr (sub j)) hz').symm
  · have keep := (TState.sep_inert_kept K.ax K.S1 K.Sle K.τS hs nd hq ho hf
        (sep_mono hG (List.prefix_append G J).isInfix) gap).1
    exact h71_side_eq K.ax H pi qi ne.symm hn
      (fun j hj => (sub j hj).elim (fun e => e ▸ pi) (fun e => e ▸ qi))
      hz hz' (keep _ _ _ _ _ hn hi hz hz')

private theorem sep_inv {G : List α} (hC : C.Axioms) (h : C.Sep G) : C.Sep (winv C.inv G) := by
  obtain ⟨f,c,hc,hf,hw,hl⟩ := h
  exact ⟨_,_,hC.root_inv _ hc,fracPower_winv C.inv hf,Loc4.winv_inf _ hw,by simpa [winv_length] using hl⟩

theorem isolated_pair (K : TC.Std C) (hθ : 4*C.S+C.τ+2 ≤ θ)
    (hcan : ∀ W, C.can (winv C.inv W) = winv C.inv (C.can W))
    (htri : ∀ d e f, C.Tri d e f → C.Tri (winv C.inv e) (winv C.inv d) (winv C.inv f))
    (H : C.WordHyp θ A) {P u S Q v R G J : List α}
    (hu : C.LongOcc θ A P u S) (hv : C.LongOcc θ A Q v R)
    (hq : succOf P.length (TState.ofWord C θ A).labels = some Q.length)
    (hG : C.Sep G) (hJ : C.Sep J) (gap : S = (G ++ J) ++ (v ++ R)) :
    ¬ (TState.ofWord C θ A).EssNonIso C P.length Q.length := by
  rintro ⟨ρ,hn,sub,hh | hh⟩
  · obtain ⟨z,z',B,B',hz,hz',hne⟩ := hh
    let φ := mirLab C θ A
    have Hw := wordHyp_winv K.ax hcan H
    have I := mirror_iso K hcan htri H Hw
    have pi := (mem_rev_labels (C := C)).mpr (succOf_mem_self _ hq)
    have qi := (mem_rev_labels (C := C)).mpr (succOf_mem _ hq)
    have sl : ∀ j ∈ ρ, j ∈ ((TState.ofWord C θ A).sys C).rev.labels :=
      fun j hj => (sub j hj).elim (fun e => e ▸ pi) (fun e => e ▸ qi)
    have sl' : ∀ j ∈ toggle P.length ρ, j ∈ ((TState.ofWord C θ A).sys C).rev.labels :=
      fun j hj => (mem_of_mem_toggle hj).elim (fun e => e ▸ pi) (sl j)
    have z₁ := I.side_of sl qi hz
    have z₂ := I.side_of sl' qi hz'
    rw [← I.toggle_map sl pi] at z₂
    have hqi : succOf (φ Q.length) (TState.ofWord C θ (winv C.inv A)).labels =
        some (φ P.length) := by
      change succOf _ ((TState.ofWord C θ (winv C.inv A)).sys C).labels = _
      rw [I.labels, I.succOf_map (fun _ h => h) qi]
      have eq := (succOf_reverse (TState.ofWord_nodup K.ax H)).mpr hq
      change succOf Q.length (TState.ofWord C θ A).labels.reverse = _ at eq
      change (succOf Q.length (TState.ofWord C θ A).labels.reverse).map φ = _
      rw [eq]; rfl
    have eP : φ P.length = (winv C.inv S).length := by rw [winv_length]; exact mirLab_eq hu
    have eQ : φ Q.length = (winv C.inv R).length := by rw [winv_length]; exact mirLab_eq hv
    have eqQ : Q = P ++ u ++ (G ++ J) := by
      apply List.append_cancel_right (bs := v ++ R)
      simpa only [gap, List.append_assoc] using hv.1.symm.trans hu.1
    have gapi : winv C.inv Q = (winv C.inv J ++ winv C.inv G) ++ (winv C.inv u ++ winv C.inv P) := by
      simp [eqQ, winv_append, List.append_assoc]
    change (TState.ofWord C θ _).Side C (ρ.map φ) (φ Q.length) _ _ at z₁
    change (TState.ofWord C θ _).Side C (toggle (φ P.length) (ρ.map φ)) (φ Q.length) _ _ at z₂
    rw [eP,eQ] at hqi z₂
    rw [eQ] at z₁
    have eq := side_of_pair K hθ Hw (longOcc_winv K.ax hv) (longOcc_winv K.ax hu) hqi
      (sep_inv K.ax hJ) (sep_inv K.ax hG) gapi (hn.map_on (fun _ hx _ hy e => I.inj (sl _ hx) (sl _ hy) e))
      (by rintro _ hj; obtain ⟨j,hj₀,rfl⟩ := List.mem_map.mp hj
          rcases sub j hj₀ with rfl | rfl
          · exact Or.inr eP
          · exact Or.inl eQ) z₁ z₂
    exact hne (S47.winv_inj K.ax eq)
  · obtain ⟨z,z',B,B',hz,hz',hne⟩ := hh
    exact hne (side_of_pair K hθ H hu hv hq hG hJ gap hn sub hz hz')

end BurnsideOdd.RightX
