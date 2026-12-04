import BurnsideOdd.Sp12AOHat

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AO

open RankCtx Blk L510 Thin

variable {α : Type*} {C : RankCtx α}

def RefAt (C : RankCtx α) (K Q e : List α) (B : ℕ) : Prop :=
  ∃ x₀ a₀ vv L₀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R W₀ : List α, a₀ ∈ C.Root ∧ C.IsCompl a₀ (x₀ ++ K) vv ∧
    (x₀ ++ K).length + (2 * C.S + C.τ + 1) * B ≤ C.n * B ∧
    C.Type2 L₀ (Q ++ (List.replicate C.τ e).flatten ++ W₀) vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R ∧
    E₂.length ≤ Q.length

def SpellRef (C : RankCtx α) (u S : List α) (lim : ℕ) : Prop :=
  ∃ (j : ℕ) (x₀ a₀ vv L₀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R : List α), a₀ ∈ C.Root ∧
    (C.τ + 1) * a₀.length ≤ (u.drop j).length ∧ C.IsCompl a₀ (x₀ ++ u.drop j) vv ∧
    (x₀ ++ u.drop j).length + (2 * C.S + C.τ + 1) * a₀.length ≤ C.n * a₀.length ∧
    C.Type2 L₀ S vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R ∧ E₂.length ≤ lim

theorem refAt_of_spell (hC : C.Axioms) {u Q e W x k y b : List α} {lim : ℕ}
    (sp : SpellRef C u (Q ++ (List.replicate C.τ e).flatten ++ W) lim) (hlim : lim ≤ Q.length)
    (hu : u = x ++ k ++ y) (hb : b ∈ C.Root) (hfb : FracPower b u)
    (hk : (C.τ + 1) * b.length ≤ k.length) :
    ∃ Kc, Kc <:+ k ++ y ∧ (C.τ + 1) * b.length ≤ Kc.length ∧ RefAt C Kc Q e b.length := by
  obtain ⟨j, x₀, a₀, vv, L₀, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R, ha₀, hl, hvv, h2, T, hE⟩ := sp
  have suf : u.drop j <:+ u := List.drop_suffix _ _
  have hfa : FracPower a₀ (u.drop j) := by
    obtain ⟨N, hN⟩ := IsCompl.fracPower hvv
    exact ⟨N, (List.suffix_append _ _).isInfix.trans hN⟩
  have hfbj : FracPower b (u.drop j) := by
    obtain ⟨N, hN⟩ := hfb
    exact ⟨N, suf.isInfix.trans hN⟩
  have hab : b.length = a₀.length := hC.root_length_eq ha₀ hb hfa hfbj hl
  have hky : k ++ y <:+ u := ⟨x, by rw [hu, List.append_assoc]⟩
  obtain ⟨z, hz⟩ := suf
  obtain ⟨z', hz'⟩ := hky
  rcases le_total (u.drop j).length (k ++ y).length with le | le
  · obtain ⟨m', -, hm⟩ := split_right (hz.trans hz'.symm) le
    exact ⟨u.drop j, ⟨m', hm.symm⟩, by rw [hab]; exact hl,
      x₀, a₀, vv, L₀, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R, W, ha₀, hvv, by rw [hab]; exact h2, T,
      by omega⟩
  · obtain ⟨m', -, hm⟩ := split_right (hz'.trans hz.symm) le
    have hvv' : C.IsCompl a₀ ((x₀ ++ m') ++ (k ++ y)) vv := by
      rw [List.append_assoc, ← hm]; exact hvv
    refine ⟨k ++ y, List.suffix_refl _, by simp only [List.length_append]; omega,
      x₀ ++ m', a₀, vv, L₀, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R, W, ha₀, hvv', ?_, T, by omega⟩
    rw [hab, List.append_assoc, ← hm]; exact h2

section SimMixed

variable {ι : Type*} [DecidableEq ι]

theorem hat_transfer_mixed (K : TC.Std C) (hSτ : C.S = C.τ) {s t : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (ht : t.InvG C) (hndt : t.labels.Nodup) (hBs : s.Bounded C)
    {D : ι → Prop} {Z : List α} (h : PSim C s t D Z) {γ : List ι} (hγ : γ.Nodup)
    (hγD : ∀ a ∈ γ, D a) {m : ι} (hm : D m) (hmγ : m ∉ γ)
    (hbefγ : ∀ ℓ ∈ γ, Before ℓ m s.labels)
    {P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀' S₀' b₀' : List α} (ho₀ : s.Occ C m P₀ x₀ k₀ y₀ S₀ b₀)
    (ho₀' : t.Occ C m P₀ x₀' k₀' y₀' S₀' b₀')
    {Q e W₁ W₂ Kc : List α} (he : e ∈ C.Root)
    (hS₀ : S₀ = Q ++ (List.replicate C.τ e).flatten ++ W₁)
    (hS₀' : S₀' = Q ++ (List.replicate C.τ e).flatten ++ W₂)
    (hKc : Kc <:+ k₀ ++ y₀) (hKl : (C.τ + 1) * b₀.length ≤ Kc.length)
    (ref : RefAt C Kc Q e b₀.length)
    {P x k y S b x' k' y' S' b' : List α} (ho : (s.run C γ).Occ C m P x k y S b)
    (ho' : (t.run C γ).Occ C m P x' k' y' S' b') (hu : x ++ k ++ y = x' ++ k' ++ y')
    {P₁ w₁ S₁ P₂ w₂ S₂ : List α}
    (H₁ : C.HatOcc P (x ++ k ++ y) S P₁ w₁ S₁) (H₂ : C.HatOcc P (x' ++ k' ++ y') S' P₂ w₂ S₂) :
    w₂ = w₁ := by
  have hms : m ∈ s.labels := (h.mem m hm).1
  have hmt : m ∈ t.labels := (h.mem m hm).2
  have hnosucc : ∀ ℓ ∈ γ, succOf m s.labels ≠ some ℓ := fun ℓ hℓ e =>
    before_asymm _ hnd (before_of_succOf _ e) (hbefγ ℓ hℓ)
  obtain ⟨ek, eyS⟩ := Blk.run_keep_right K γ s hs hnd hγ hmγ hbefγ ho₀ ho
  obtain ⟨Pr, xr, yr, Sr, br, hor, hbr, -, -, -, hyr⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hγ hmγ s hs ho₀
  obtain ⟨-, -, -, hyy, -, hbb⟩ := TState.occ_unique K.ax ho hor
  have hyl : y.length = y₀.length := by rw [hyy]; exact hyr hnosucc
  obtain ⟨hy0, hSS⟩ := List.append_inj eyS hyl
  have hbefγt : ∀ ℓ ∈ γ, Before ℓ m t.labels := by
    intro ℓ hℓ
    obtain ⟨Pℓ, xℓ, kℓ, yℓ, Sℓ, bℓ, hoℓ⟩ := TState.occ_exists hs (h.mem ℓ (hγD ℓ hℓ)).1
    obtain ⟨-, xℓ', kℓ', yℓ', Sℓ', bℓ', hoℓ', -⟩ := h.occ ℓ (hγD ℓ hℓ) Pℓ xℓ kℓ yℓ Sℓ bℓ hoℓ
    have hne : ℓ ≠ m := fun e => hmγ (e ▸ hℓ)
    exact TC.before_transfer K hs hnd ht hndt (hbefγ ℓ hℓ) (h.mem ℓ (hγD ℓ hℓ)).2 hmt hne hoℓ
      ho₀ hoℓ' ho₀'
  have hnosucct : ∀ ℓ ∈ γ, succOf m t.labels ≠ some ℓ := fun ℓ hℓ e =>
    before_asymm _ hndt (before_of_succOf _ e) (hbefγt ℓ hℓ)
  obtain ⟨ek', eyS'⟩ := Blk.run_keep_right K γ t ht hndt hγ hmγ hbefγt ho₀' ho'
  obtain ⟨Pr', xr', yr', Sr', br', hor', -, -, -, -, hyr'⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hγ hmγ t ht ho₀'
  obtain ⟨-, -, -, hyy', -, -⟩ := TState.occ_unique K.ax ho' hor'
  have hyl' : y'.length = y₀'.length := by rw [hyy']; exact hyr' hnosucct
  obtain ⟨-, hSS'⟩ := List.append_inj eyS' hyl'
  obtain ⟨hM, hcr, hfc, hkc⟩ := occAux_data _ _ _ ho
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word ho]
    exact (TState.invG_run K.ax K.S1 K.Sle K.τS γ s hs).1
  have hA₂ : P ++ (x' ++ k' ++ y') ++ S' ∈ C.Can := by
    rw [← TState.occ_word ho']
    exact (TState.invG_run K.ax K.S1 K.Sle K.τS γ t ht).1
  have h1 : (C.τ + 1) * b.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]
    omega
  have hμ := mu_run K.ax K.S1 K.Sle K.τS hs hnd hBs ho₀ hγ hmγ ho
  have hbl : b.length = b₀.length := by omega
  obtain ⟨pre, hpre⟩ := hKc
  have hu2 : x ++ k ++ y = (x ++ pre) ++ Kc := by
    rw [ek, hy0, show x ++ k₀ ++ y₀ = x ++ (k₀ ++ y₀) from List.append_assoc _ _ _, ← hpre,
      List.append_assoc]
  obtain ⟨xr0, a₀, vv, L₀, L'₀, D₁₀, D₂₀, D₃₀, v'₀, E₁₀, E₂₀, E₃₀, R₀, W₀, ha₀, hvv, h2₀, T₀,
    hE₂⟩ := ref
  rw [hSS, hS₀] at hA hM H₁
  rw [hSS', hS₀', ← hu] at hA₂ H₂
  exact hat_mixed K.ax hSτ he hA hA₂ hM hcr hfc h1 hμ hu2 (by rw [hbl]; exact hKl) ha₀ hvv
    (by rw [hbl]; exact h2₀) T₀ hE₂ H₁ H₂

end SimMixed

section Sides

theorem side_dir_mixed (K : TC.Std C) (hSτ : C.S = C.τ) {s t : TState ℕ α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (ht : t.InvG C) (hndt : t.labels.Nodup) (hBs : s.Bounded C)
    (hBt : t.Bounded C) {D : ℕ → Prop} {Z : List α} (h : PSim C s t D Z) {W : List ℕ}
    (hWD : ∀ c ∈ W, D c) {ℓ : ℕ} (hℓ : ℓ ∈ W) (hbef : ∀ c ∈ W, c ≠ ℓ → Before c ℓ s.labels)
    {P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀' S₀' b₀' : List α} (ho₀ : s.Occ C ℓ P₀ x₀ k₀ y₀ S₀ b₀)
    (ho₀' : t.Occ C ℓ P₀ x₀' k₀' y₀' S₀' b₀')
    {Q e W₁ W₂ Kc : List α} (he : e ∈ C.Root)
    (hS₀ : S₀ = Q ++ (List.replicate C.τ e).flatten ++ W₁)
    (hS₀' : S₀' = Q ++ (List.replicate C.τ e).flatten ++ W₂)
    (hKc : Kc <:+ k₀ ++ y₀) (hKl : (C.τ + 1) * b₀.length ≤ Kc.length)
    (ref : RefAt C Kc Q e b₀.length)
    {ρ : List ℕ} (nρ : ρ.Nodup) (hρ : ∀ c ∈ ρ, c ∈ W) {i : ℕ} (hi : i ∈ W) {z : List α}
    {B : ℕ} (hz : s.Side C ρ i z B) : t.Side C ρ i z B := by
  have hSle : C.S ≤ C.τ := hSτ.le
  have hρD : ∀ c ∈ ρ, D c := fun c hc => hWD c (hρ c hc)
  by_cases hℓρ : ℓ ∈ ρ
  · by_cases hiℓ : i = ℓ
    · subst hiℓ
      rw [TState.side_of_mem hℓρ] at hz
      obtain ⟨P, x, k, y, S, b, P', S', ho, hH, hB⟩ := hz
      have hγ := nρ.erase i
      have hiγ : i ∉ ρ.erase i := not_mem_erase_self nρ i
      have hγD : ∀ c ∈ ρ.erase i, D c := fun c hc => hρD c (List.mem_of_mem_erase hc)
      have hbefγ : ∀ c ∈ ρ.erase i, Before c i s.labels := fun c hc =>
        hbef c (hρ c (List.mem_of_mem_erase hc)) (fun e => hiγ (e ▸ hc))
      obtain ⟨Z', h'⟩ := psim_run K (ρ.erase i) hs hnd ht hndt h hγ hγD
        (fun c hc => ⟨i, hWD i hℓ, hiγ, hbefγ c hc⟩)
      obtain ⟨-, x', k', y', S₂, b', ho', hu⟩ := h'.occ i ⟨hWD i hℓ, hiγ⟩ P x k y S b ho
      obtain ⟨z', B', hz'⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS ht hndt hBt
        (h.mem i (hWD i hℓ)).2 nρ
      rw [TState.side_of_mem hℓρ] at hz'
      obtain ⟨Q', x₂, k₂, y₂, S₃, b₂, Q'', T', ho₂, hH₂, -⟩ := hz'
      obtain ⟨eQ, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax ho' ho₂
      subst eQ ex ek ey eS
      have hzz := hat_transfer_mixed K hSτ hs hnd ht hndt hBs h hγ hγD (hWD i hℓ) hiγ hbefγ
        ho₀ ho₀' he hS₀ hS₀' hKc hKl ref ho ho' hu hH hH₂
      subst hzz
      obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
      obtain ⟨-, hbr', hfb', -⟩ := occAux_data _ _ _ ho'
      have hbb : b'.length = b.length := K.ax.root_length_eq hbr hbr' hfb
        (by rw [hu]; exact hfb') (by simp only [List.length_append]; omega)
      rw [TState.side_of_mem hℓρ]
      exact ⟨P, x', k', y', S₂, b', Q'', T', ho', hH₂, by rw [hB, hbb]⟩
    · exact Blk.side_transfer_last K hSle hs hnd ht hndt hBs hBt h nρ hρD hℓρ
        (fun b hb hbne => hbef b (hρ b hb) hbne) (hWD i hi) (hbef i hi hiℓ) hz
  · by_cases hiℓ : i = ℓ
    · subst hiℓ
      exact Blk.side_transfer_unturned K hs hnd ht hndt h nρ hρD
        (fun c hc => ⟨i, hWD i hℓ, hℓρ, hbef c (hρ c hc) (fun e => hℓρ (e ▸ hc))⟩)
        (hWD i hℓ) hℓρ hz
    · exact L510.side_transfer K hs hnd ht hndt hBs hBt h nρ hρD (hWD ℓ hℓ) hℓρ
        (fun c hc => hbef c (hρ c hc) (fun e => hℓρ (e ▸ hc))) (hWD i hi) (hbef i hi hiℓ) hz

end Sides

section Tower

open RankR Ind S71 S71b S71c S71d Sp12X Sp12U

theorem shared_one {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞)) (hn : 449 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 12)
    (hd : d ∈ (ctxR T).Root)
    (H : (ctxR T).WordHyp 63 (X++R)) (H' : (ctxR T).WordHyp 63 (X++R'))
    (hl : (ctxR T).LongOcc 63 (X++R) P u S) (hu : P.length+u.length ≤ U.length)
    (spell : SpellRef (ctxR T) u ((U.drop (P.length+u.length) ++ F) ++ GapMid.pw d 12 ++ R)
      (U.length-(P.length+u.length))) :
    ∃ W J J', SharedEnd ((TState.ofWord (ctxR T) 63 (X++R)).sys (ctxR T))
      ((TState.ofWord (ctxR T) 63 (X++R')).sys (ctxR T)) W J J' P.length := by
  classical
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  have fl : U.length<X.length := by
    have pos := (K.ax.root_primitive d hd).length_pos
    rw [eq]; simp only [List.length_append,GapMid.length_pw]; omega
  let z := P.length
  have hguard : OccAt C 63 (X++R) z u := ⟨P,S,hl,rfl⟩
  have zm := hguard.mem_labels K.ax H
  have ez : EndIn C 63 (X++R) X z := by
    refine ⟨u,S,?_,lt_of_le_of_lt hu fl⟩
    have e : (X++R).take z=P := by rw [hl.1,List.append_assoc,List.take_left]
    rwa [e]
  obtain ⟨V,A,B,l₁,l₂,inV⟩ := longStarts_split (R':=R') ez
  let W := V++[z]
  have e₁ : (TState.ofWord C 63 (X++R)).labels=W++A := by
    rw [TState.ofWord_labels K.ax H,l₁]; simp [W]
  have e₂ : (TState.ofWord C 63 (X++R')).labels=W++B := by
    rw [TState.ofWord_labels K.ax H',l₂]; simp [W]
  have zW : z ∈ W := by simp [W]
  have bounds (i) (hi : i ∈ W) : i ≤ z ∧ EndIn C 63 (X++R) X i ∧ EndIn C 63 (X++R') X i := by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨lt,a,b⟩ := inV _ hi; exact ⟨lt.le,a,b⟩
    · obtain rfl := List.mem_singleton.mp hi; exact ⟨le_rfl,ez,ez.transfer⟩
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have side : SideEqOn ((TState.ofWord C 63 (X++R)).sys C) ((TState.ofWord C 63 (X++R')).sys C) (· ∈ W) := by
    have sim := psim_ofWord K.ax H H'
    have sim' := psim_ofWord K.ax H' H
    have D₁ (i) (hi : i ∈ W) := inX_of_endIn K.ax H (bounds _ hi).2.1
    have D₂ (i) (hi : i ∈ W) := inX_of_endIn K.ax H' (bounds _ hi).2.2
    obtain ⟨P₀,x,k₀,y,S₀,b₀,o⟩ := TState.occ_exists (TState.ofWord_invG K.ax H) zm
    obtain ⟨_,x',k',y',S₁,b',o',eu⟩ := sim.occ z (D₁ _ zW) P₀ x k₀ y S₀ b₀ o
    obtain ⟨pz,long⟩ := TState.ofWord_occ K.ax H o
    obtain ⟨_,long'⟩ := TState.ofWord_occ K.ax H' o'
    have ov : OccAt C 63 (X++R) z (x++k₀++y) := ⟨P₀,S₀,long,pz⟩
    have uu : x++k₀++y = u := ov.unique hguard
    have hle : z+(x++k₀++y).length ≤ U.length := by rw [uu];exact hu
    let endz := z+(x++k₀++y).length
    have endz_eq : endz = P.length+u.length := by simp only [endz, z, uu]
    let N := U.drop endz ++ F
    have rest (J : Wd m) : (X++J).drop endz=(N++[])++GapMid.pw d 12++J := by
      rw [eq]; simp only [List.append_assoc,List.append_nil,N]
      rw [List.drop_append_of_le_length (show endz ≤ U.length from hle)]
    have ss {J S₂ t : Wd m} (hw : X++J=P₀++t++S₂) (et : t=x++k₀++y) :
        S₂=N++(List.replicate C.τ d).flatten++J := by
      have e : (P₀++t).length=endz := by simp [endz,et,pz]
      have := rest J; rw [hw,← e,List.drop_left] at this
      rw [this, List.append_nil]; rfl
    have sb₁ := ss long.1 rfl
    have sb₂ := ss long'.1 eu.symm
    obtain ⟨hM₀,hcr₀,hfc₀,hkc₀⟩ := occAux_data _ _ _ o
    have spell' : SpellRef C u (N++(List.replicate C.τ d).flatten++R) (U.length-endz) := by
      rw [show N = U.drop (P.length+u.length) ++ F by simp only [N, endz_eq], endz_eq]; exact spell
    have hlim : U.length-endz ≤ N.length := by
      simp only [N,List.length_append,List.length_drop]; omega
    obtain ⟨Kc,hKc,hKl,ref⟩ := refAt_of_spell K.ax spell' hlim uu.symm hcr₀ (uu ▸ hfc₀) hkc₀
    obtain ⟨hM₁,hcr₁,hfc₁,hkc₁⟩ := occAux_data _ _ _ o'
    obtain ⟨Kc',hKc',hKl',ref'⟩ := refAt_of_spell K.ax spell' hlim (uu.symm.trans eu) hcr₁ ((uu.symm.trans eu) ▸ hfc₁) hkc₁
    have bef {J : Wd m} {tail : List ℕ} (ord : (TState.ofWord C 63 (X++J)).labels.Pairwise (· < ·))
        (l : (TState.ofWord C 63 (X++J)).labels=W++tail) (i) (hi : i∈W) (ne : i≠z) :
        Before i z (TState.ofWord C 63 (X++J)).labels :=
      (before_iff_lt _ ord (l ▸ List.mem_append_left _ hi) (l ▸ List.mem_append_left _ zW)).mpr
        (lt_of_le_of_ne (bounds _ hi).1 ne)
    intro ρ nd sub i hi v₀ b
    constructor
    · exact side_dir_mixed K rfl (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H)
        (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H') (TState.ofWord_bounded K.ax H)
        (TState.ofWord_bounded K.ax H') sim D₁ zW (bef ord₁ e₁) o o' hd sb₁ sb₂ hKc hKl ref
        nd sub hi
    · exact side_dir_mixed K rfl (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H')
        (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H) (TState.ofWord_bounded K.ax H')
        (TState.ofWord_bounded K.ax H) sim' D₂ zW (bef ord₂ e₂) o' o hd sb₂ sb₁ hKc' hKl' ref'
        nd sub hi
  refine ⟨W,A,B,H.sysAx K.ax,H'.sysAx K.ax,e₁,e₂,side,zW,?_⟩
  cases hs : succOf z W with
  | none => rfl
  | some q =>
    rw [e₁] at ord₁
    have lt := ofWord_succOf_lt _ (List.pairwise_append.mp ord₁).1 hs
    have le := (bounds q (succOf_mem _ hs)).1
    omega

end Tower

end BurnsideOdd.Sp12AO
