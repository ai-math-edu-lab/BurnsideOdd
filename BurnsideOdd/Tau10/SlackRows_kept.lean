import BurnsideOdd.Tau10.SlackRows_forward_bands

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx S47h S71c S71d

variable {α : Type*} {C : RankCtx α} {A W P u S L U R a b v : List α} {θ D : ℕ}

theorem kept_at_start (K : TC.Std C) (H : C.WordHyp θ A) (seam : C.LongOcc θ A L U R)
    (turn : TurnG C A W L U R a b) (comp : C.IsCompl a U b)
    (occ : C.LongOcc θ A P u S) (lt : P.length<L.length)
    (side : (TState.ofWord C θ A).Side C [L.length] P.length v D) :
    ∃ T c, W=P++v++T ∧ C.MaxOcc P v T ∧ c∈C.Root ∧ FracPower c v ∧ c.length=D := by
  let st := TState.ofWord C θ A
  have inv := TState.ofWord_invG K.ax H
  have nd := TState.ofWord_nodup K.ax H
  obtain ⟨lm,x,k,y,d,eq,os⟩ := TState.ofWord_occ_of_long K.ax H seam
  have word : (st.step C L.length).word=W :=
    (TState.step_word_of_occ K.ax K.S1 K.Sle K.τS st inv os turn.root (eq ▸ comp)).trans turn.hB.symm
  obtain ⟨pm,l,c,r,d₀,_,oo⟩ := TState.ofWord_occ_of_long K.ax H occ
  have bef := (L510.before_iff_lt _ (TState.ofWord_sorted K.ax H) pm lm).mpr lt
  obtain ⟨r',T,d',m,_⟩ := TC.occ_step_keep_left K inv nd bef oo
  obtain ⟨Q,x',k',y',S',c',m',ev,ed⟩ := (TState.side_of_not_mem (by simpa using lt.ne)).mp side
  change (st.step C L.length).Occ C P.length Q x' k' y' S' c' at m'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,sz⟩ := TState.occ_unique K.ax m m'
  subst v
  obtain ⟨mx,hc,fc,_⟩ := occAux_data _ _ _ m
  exact ⟨T,d',word ▸ TState.occ_word m,mx,hc,fc,by omega⟩

open private same_at_start from BurnsideOdd.Tau10.SlackRows_designated in
theorem kept_at_guard (K : TC.Std C) (H : C.WordHyp θ A) (seam : C.LongOcc θ A L U R)
    (turn : TurnG C A W L U R a b) (comp : C.IsCompl a U b)
    (occ : C.LongOcc θ A P u S) (lt : P.length<L.length) (held : OccAt C θ W P.length u)
    (side : (TState.ofWord C θ A).Side C [L.length] P.length v D) : v=u := by
  obtain ⟨T,_,e,mx,_⟩ := kept_at_start K H seam turn comp occ lt side
  obtain ⟨Q,R',e',same⟩ := held
  have pre : Q=P := by
    have l : W.take Q.length=Q := by rw [e'.1,List.append_assoc];exact List.take_left
    have r : W.take P.length=P := by rw [e,List.append_assoc];exact List.take_left
    rw [same,r] at l;exact l.symm
  subst Q
  have eq : v++T=u++R' := List.append_cancel_left (as:=P) (by simpa only [List.append_assoc] using e.symm.trans e'.1)
  exact (same_at_start eq mx e'.2.1).1

end BurnsideOdd.TenRows.SlackRows
