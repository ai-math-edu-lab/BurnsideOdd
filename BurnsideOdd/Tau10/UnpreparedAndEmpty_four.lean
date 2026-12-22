import BurnsideOdd.Tau10.UnpreparedAndEmpty_pair

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid L510

private theorem on_pair {α : Type*} {C : RankCtx α} (K : TC.Std C) {st : TState ℕ α}
    (hs : st.InvG C) (nd : st.labels.Nodup) (bd : st.Bounded C)
    {i j d e : ℕ} (ne : i≠j) (im : i∈st.labels) {u : List α}
    (one : st.Side C [i] i u d) (two : st.Side C [i,j] i u e)
    {γ : List ℕ} (ng : γ.Nodup) (inG : i∈γ) (sub : ∀ k∈γ,k=i ∨ k=j)
    {v : List α} {B} (side : st.Side C γ i v B) : v=u := by
  by_cases jm : j∈γ
  · have ns : [i,j].Nodup := by simp [ne]
    have perm : γ.Perm [i,j] := (List.perm_ext_iff_of_nodup ng ns).mpr (by
      intro k;simp only [List.mem_cons,List.not_mem_nil,or_false];grind)
    exact (Seam5.side_unique K hs nd bd ns im ((TState.side_perm K.ax K.S1 K.Sle K.τS hs perm ng).mp side) two).1
  · have perm : γ.Perm [i] := (List.perm_ext_iff_of_nodup ng (List.nodup_singleton _)).mpr (by
      intro k;simp only [List.mem_singleton];grind)
    exact (Seam5.side_unique K hs nd bd (List.nodup_singleton _) im
      ((TState.side_perm K.ax K.S1 K.Sle K.τS hs perm ng).mp side) one).1

private theorem paired_test {α : Type*} {C : RankCtx α} (K : TC.Std C) {θ : ℕ} {W : List α}
    (H : C.WordHyp θ W) {i j d e : ℕ} {u : List α}
    (ne : i≠j) (im : i∈(TState.ofWord C θ W).labels) (jm : j∈(TState.ofWord C θ W).labels)
    (one : (TState.ofWord C θ W).Side C [i] i u d)
    (two : (TState.ofWord C θ W).Side C [i,j] i u e)
    (keep : ∀ γ z z' B B', γ.Nodup → i∉γ → (TState.ofWord C θ W).Side C γ i z B →
      (TState.ofWord C θ W).Side C (toggle j γ) i z' B' → z.length=z'.length)
    {γ : List ℕ} (ng : γ.Nodup) (sub : ∀ k∈γ,k=i ∨ k=j)
    {z z' B B'} (h : (TState.ofWord C θ W).Side C γ i z B)
    (h' : (TState.ofWord C θ W).Side C (toggle j γ) i z' B') : z=z' := by
  by_cases inside : i∈γ
  · have f := @on_pair _ _ K _ (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H)
      (TState.ofWord_bounded K.ax H) _ _ _ _ ne im _ one two
    exact (f ng inside sub h).trans (f (toggle_nodup ng) ((mem_toggle_of_ne ne).mpr inside)
      (fun a ha => (mem_of_mem_toggle ha).elim Or.inr (sub a)) h').symm
  · exact h71_side_eq K.ax H im jm ne.symm ng (fun a ha => (sub a ha).elim (· ▸ im) (· ▸ jm))
      h h' (keep _ _ _ _ _ ng inside h h')

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)}

open private singleton_side from BurnsideOdd.Tau10.UnpreparedAndEmpty_supported in
theorem four_tests (floor : 377≤n) {W P z S Q : Wd m} (H : (ctxR s.val).WordHyp 53 W)
    (oz : (ctxR s.val).LongOcc 53 W P z S) (square : PairSquare (ctxR s.val) W P z S Q)
    (succ : succOf P.length (TState.ofWord (ctxR s.val) 53 W).labels=some Q.length) :
    ¬(TState.ofWord (ctxR s.val) 53 W).EssNonIso (ctxR s.val) P.length Q.length := by
  let C := ctxR s.val
  let K := ctxR_std s.val (by decide) (by omega)
  let st := TState.ofWord C 53 W
  obtain ⟨b,U,g,h,c,v,d,t,L,V,L',V',B,R,T,D,ob,hc,cv,hd,dt,g0,h0,hit,mz,g1,dbl,mh,G,sep,gap⟩ := square
  have hs := TState.ofWord_invG K.ax H
  have nd := TState.ofWord_nodup K.ax H
  have ne := succOf_ne _ nd succ
  have bef := before_of_succOf _ succ
  have pm := succOf_mem_self _ succ
  have qm := succOf_mem _ succ
  obtain ⟨_,x,kz,y,az,zw,og⟩ := TState.ofWord_occ_of_long K.ax H oz
  obtain ⟨_,f,kb,tb,ab,bw,oh⟩ := TState.ofWord_occ_of_long K.ax H ob
  have keep := TState.sep_inert_kept K.ax K.S1 K.Sle K.τS hs nd succ og oh sep (bw ▸ gap)
  obtain ⟨d0,sg0⟩ := singleton_side K H oz g0
  obtain ⟨e0,sh0⟩ := singleton_side K H ob h0
  obtain ⟨yn,ts,an,on,_⟩ := TC.occ_step_keep_left K hs nd bef og
  have wb := TState.step_word_of_occ K.ax K.S1 K.Sle K.τS st hs oh hd (bw ▸ dt)
  obtain ⟨_,zn,tN⟩ := C.maxOcc_eq_of_start (TState.occ_word on) (wb.trans hit)
    (occAux_data _ _ _ on).1 mz rfl
  subst ts
  have sg1 : st.Side C [P.length,Q.length] P.length g an.length := by
    apply (TState.side_of_mem (by simp)).mpr
    exact ⟨P,x,kz,yn,T,an,L',V',by simpa [TState.run] using on,zn.symm ▸ g1,rfl⟩
  have hbs := TState.invG_step K.ax K.S1 K.Sle K.τS Q.length st hs
  have wz := TState.step_word_of_occ K.ax K.S1 K.Sle K.τS _ hbs on hc (zn.symm ▸ cv)
  have commute := TState.step_comm_of_invG K.ax K.S1 K.Sle K.τS hs ne
  have both : ((st.step C P.length).step C Q.length).word=D++h++R :=
    (congrArg (TState.word) commute).trans (wz.trans dbl)
  obtain ⟨Pn,xn,cn,oc,_⟩ := TC.occ_step_keep_right K hs nd bef oh
  have bo : st.Side C [] Q.length b ab.length :=
    (TState.side_of_not_mem (by simp)).mpr ⟨Q,f,kb,tb,U,ab,oh,bw,rfl⟩
  have bn : st.Side C (toggle P.length []) Q.length (xn++kb++tb) cn.length := by
    apply (TState.side_of_not_mem (by simp [toggle,Ne.symm ne])).mpr
    exact ⟨Pn,xn,kb,tb,U,cn,by simpa [toggle,TState.run] using oc,rfl,rfl⟩
  have same := h71_side_eq K.ax H qm pm ne List.nodup_nil (by simp) bo bn
    (keep.2 _ _ _ _ _ .nil (by simp) bo bn)
  have nz : [Q.length,P.length].Nodup := by simp [Ne.symm ne]
  obtain ⟨h',e1,sh1⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS hs nd (TState.ofWord_bounded K.ax H) qm nz
  obtain ⟨p₂,x₂,k₂,y₂,s₂,a₂,l₂,r₂,oc₂,hh,_⟩ := (TState.side_of_mem (by simp)).mp sh1
  simp only [List.erase_cons_head] at oc₂
  change (st.step C P.length).Occ C Q.length p₂ x₂ k₂ y₂ s₂ a₂ at oc₂
  obtain ⟨ep,ex,ek,ey,es,_⟩ := TState.occ_unique K.ax oc oc₂
  subst p₂ x₂ k₂ y₂ s₂
  rw [←same] at hh
  obtain ⟨a,ha,fr,big⟩ := ob.2.2
  have room := H.semi Q b U a ob.1 ob.2.1 ha fr big
  change b.length+74*a.length≤n*a.length at room
  have endeq : R=r₂ := by
    have lo : (C.τ+1)*a.length≤b.length := by change 11*_≤_;omega
    have hi : b.length+(2*C.S+C.τ+1)*a.length≤C.n*a.length := by change _+31*_≤n*_;omega
    exact TC.hat_same_end (P:=Q) (P₂:=Pn) (x:=[]) (x₂:=[]) (k:=b) (y:=[]) K.ax ha
      (by simpa using fr) lo (by simpa using hi) (by simpa using hi) (by simpa using h0) (by simpa using hh)
  obtain ⟨e,q,he,compl,atH⟩ := hh.word
  have hzs := TState.invG_step K.ax K.S1 K.Sle K.τS P.length st hs
  have wy := TState.step_word_of_occ K.ax K.S1 K.Sle K.τS _ hzs oc he (same ▸ compl)
  have maxH := hh
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,maxH⟩ := maxH
  have eH := (L510.maxOcc_eq_of_end (wy.trans atH) both maxH mh (congrArg List.length endeq.symm)).2.1
  rw [eH] at sh1
  intro ⟨γ,ng,sub,alt⟩
  rcases alt with ⟨u,v,_,_,l,r,neq⟩|⟨u,v,_,_,l,r,neq⟩
  · exact neq (paired_test K H ne.symm qm pm sh0 sh1 keep.2 ng (fun a ha => (sub a ha).symm) l r)
  · exact neq (paired_test K H ne pm qm sg0 sg1 keep.1 ng sub l r)

end BurnsideOdd.TenRows.UnpreparedAndEmpty
