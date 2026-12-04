import BurnsideOdd.TwoPowYC

namespace BurnsideOdd.FarPre

open RankCtx L510 S71 S71b S71c Blk Loc4 Inert GapMid TwoPowY

variable {α ι : Type*} [DecidableEq ι] {C : RankCtx α}

def LongHat (C : RankCtx α) (r : TState ι α) (i : ι) (first cut : ℕ) : Prop :=
    ∃ P₀ x₀ k₀ y₀ S₀ b₀ a v L D₁ D₂ D₃ v' E₁ E₂ E₃ R' w t R'',
      r.Occ C i P₀ x₀ k₀ y₀ S₀ b₀ ∧ a ∈ C.Root ∧
      C.IsCompl a (x₀ ++ k₀ ++ y₀) v ∧ C.Type2 P₀ S₀ v L D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧
      E₂.length < first ∧ cut ≤ E₂.length + w.length ∧
      (∃ P' l S', L ++ D₃ = P' ++ l ∧ E₃ ++ R' = (E₃ ++ w) ++ S' ∧
        C.MaxOcc P' (l ++ v' ++ (E₃ ++ w)) S') ∧
      w ≠ [] ∧ E₁ = E₃ ++ w ++ t ∧ R' = w ++ R'' ∧
      (E₃ ++ w).length < C.S * a.length ∧ C.cls (w ++ t ++ E₂) = 1 ∧
      (x₀ ++ k₀ ++ y₀) ++ winv C.inv t <+: (List.replicate C.n a).flatten

theorem long_of_not_hatSep (K : TC.Std C) {s : TState ι α} (hs : s.InvG C)
    (hn : s.labels.Nodup) (hBd : s.Bounded C) {i q : ι}
    (hiq : succOf i s.labels = some q)
    {P x k y S b Q xq kq yq Sq bq G₀ B H : List α}
    (hi : s.Occ C i P x k y S b) (hq : s.Occ C q Q xq kq yq Sq bq)
    (hG : C.Sep G₀) (hH : C.Sep H) (hgap : S = ((G₀ ++ B) ++ H) ++ ((xq ++ kq ++ yq) ++ Sq))
    {γ : List ι} (hnγ : γ.Nodup) (hiγ : i ∉ γ) (hqγ : q ∉ γ)
    (hbad : ¬ HatSep C (s.run C γ) i q) :
    LongHat C (s.run C γ) i G₀.length (G₀ ++ B).length := by
  classical
  let r := s.run C γ
  have hr := TState.invG_run K.ax K.S1 K.Sle K.τS γ s hs
  have hnr := TState.labels_run_nodup C γ s hn
  have hiqr := TState.succOf_run C γ s hiγ hqγ hiq
  let G := G₀ ++ B
  have sepG : C.Sep G := sep_mono hG (List.prefix_append G₀ B).isInfix
  have hGH : C.Sep (G ++ H) := sep_mono sepG (List.prefix_append G H).isInfix
  unfold HatSep at hbad
  push Not at hbad
  obtain ⟨P₀,x₀,k₀,y₀,S₀,b₀,P',z,S',ho,hat,Q',X',K',Y',T',B',ho',fail⟩ := hbad
  obtain ⟨Q₁,X₁,K₁,Y₁,T₁,B₁,h₁⟩ := TState.occ_exists hr (succOf_mem _ hiqr)
  have gap := occ_gap_run K.ax K.S1 K.Sle K.τS hs hn hiq hi hq hGH hgap hnγ hiγ hqγ ho h₁
  have ex := TState.iso_right_of_sep K.ax K.S1 K.Sle K.τS hr hnr hiqr ho h₁ hGH gap ho'
  obtain ⟨ek, et⟩ := occAux_step_succ r.tail [] r.head hnr hiqr h₁ ho'
  let U := (X₁ ++ K₁ ++ Y₁) ++ T₁
  have eu : (X' ++ K' ++ Y') ++ T' = U := by simp [U, ex, ek, List.append_assoc, et]
  obtain ⟨a,v,L,D₁,D₂,D₃,v',E₁,E₂,E₃,R',l,p,ha,hv,tr,eL,eR,ez,hm⟩ := hat
  have old : S₀ = G ++ (H ++ U) := by simpa [List.append_assoc, U] using gap
  have trG := old ▸ tr
  obtain ⟨f,c,hc,hf,hfG,hl⟩ := sepG
  obtain ⟨J,hJ,gJ,rJ⟩ := K.ax.isolated_right trG hc hf hfG hl
  have word := TState.step_word_of_occ K.ax K.S1 K.Sle K.τS r hr ho ha hv
  have Qeq : Q' = L ++ D₃ ++ v' ++ E₃ ++ J ++ H := by
    have e := (TState.occ_word ho').symm.trans (word.trans tr.hres)
    rw [List.append_assoc Q', eu, rJ] at e
    apply List.append_cancel_right (bs := U)
    simpa only [List.append_assoc] using e
  have reaches : E₃.length + J.length ≤ p.length := by
    by_contra! short
    have pp : p <+: E₃ ++ J := by
      apply List.prefix_of_prefix_length_le (l₃ := E₃ ++ R')
      · exact ⟨S', eR.symm⟩
      · exact ⟨H ++ U, by simp [rJ, List.append_assoc]⟩
      · simp; omega
    obtain ⟨M, eM⟩ := pp
    have hM : M ≠ [] := by
      intro e
      rw [e, List.append_nil] at eM
      have := congrArg List.length eM
      simp at this
      omega
    have ee : Q' = P' ++ z ++ M ++ H := by
      rw [Qeq, ez]
      simp only [← List.append_assoc]
      rw [← eL]
      simpa only [List.append_assoc] using congrArg (fun l' => L ++ D₃ ++ v' ++ l' ++ H) eM.symm
    exact fail M H hM hH ee
  obtain ⟨hm₀,hb,hfb,hkb⟩ := occAux_data _ _ _ ho
  have hlb : (C.τ + 1) * b₀.length ≤ (x₀ ++ k₀ ++ y₀).length := by
    simp only [List.length_append]; omega
  have ab := K.ax.root_length_eq hb ha hfb hv.fracPower hlb
  have mu := mu_run K.ax K.S1 K.Sle K.τS hs hn hBd hi hnγ hiγ ho
  have eμ : (2 * C.S + C.τ + 1) * b₀.length =
      2 * (C.S * b₀.length) + C.τ * b₀.length + b₀.length := by ring
  have cost := K.ax.cost_remainder ha hv tr
  have hvlen := hv.length
  rw [ab] at cost hvlen
  have bp := (K.ax.root_primitive _ hb).length_pos
  have hp₀ : 0 < J.length := List.length_pos_of_ne_nil hJ
  have hfrac := isFrac_infix hm.1 (show v' ++ p <:+: z from
    ⟨l, [], by simp [ez, List.append_assoc]⟩)
  have ep : (C.τ + 1) * b₀.length = C.τ * b₀.length + b₀.length := by ring
  obtain ⟨w,t,R'',pw,ew,er,wn,sl,cl,pr⟩ := hat_long_shape K.ax ha
    (TState.occ_word ho ▸ hr.1) hm₀ hv (by rw [ab]; omega) (by rw [ab]; omega) tr
    (by rw [ab]; omega) (show p <+: E₃ ++ R' from ⟨S', eR.symm⟩) hfrac (by omega)
  rw [pw, List.length_append] at reaches
  have g := congrArg List.length gJ
  simp only [List.length_append] at g
  have old₀ : S₀ = G₀ ++ (B ++ H ++ U) := by simp [old, G, List.append_assoc]
  obtain ⟨f₀,c₀,hr₀,hf₀,hin₀,hl₀⟩ := hG
  obtain ⟨J₀,ne₀,eq₀,-⟩ := K.ax.isolated_right (old₀ ▸ tr) hr₀ hf₀ hin₀ hl₀
  have n₀ := List.length_pos_of_ne_nil ne₀
  have g₀ := congrArg List.length eq₀
  simp only [List.length_append] at g₀
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ho,ha,hv,tr,by omega,?_,?_,wn,ew,er,pw ▸ sl,cl,pr⟩
  · change G.length ≤ _; omega
  · exact ⟨P', l, S', eL, pw ▸ eR, (ez.trans (by rw [pw])) ▸ hm⟩

end BurnsideOdd.FarPre
