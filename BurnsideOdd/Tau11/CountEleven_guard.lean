import BurnsideOdd.Tau11.CountEleven_tester
import BurnsideOdd.Seam5E

namespace BurnsideOdd.CountEleven
open RankCtx Ind L510 S71 S71b S71c S71d GapMid Thin

variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
local notation "C" => RankR.ctxR T

private theorem shared_segment {α : Type*} {L R R' : List α} {i j : ℕ} (h : j ≤ L.length) :
    seg (L++R) i j = seg (L++R') i j := by
  simp only [seg, List.take_append_of_le_length h]

private theorem occ_segment {A u : Wd m} {i : ℕ} (o : OccAt C 58 A i u) :
    seg A i (i+u.length) = u := by
  obtain ⟨P,S,oc,rfl⟩ := o
  exact GapMid.seg_eq oc.1

private theorem extend_segment (ax : (C).Axioms) {A a : Wd m} {i j : ℕ}
    (ha : a ∈ (C).Root) (ij : i ≤ j) (ja : j ≤ A.length)
    (hf : FracPower a (seg A i j)) (big : i+58*a.length ≤ j) :
    ∃ p w, p ≤ i ∧ j ≤ p+w.length ∧ OccAt C 58 A p w ∧ FracPower a w := by
  obtain ⟨p,e,pi,je,pe,ea,hm⟩ := maxOcc_ext C A ij ja ⟨a,ha,hf⟩
  obtain ⟨b,hb,fb⟩ := hm.1
  have hlen := GapMid.length_seg A ij ja
  have sub := S71.fracPower_infix fb (seg_sub A pi je)
  obtain ⟨j₀,hj₀⟩ := root_ident ax ha hb hf sub (by change (11+2)*a.length ≤ _; omega)
  have full := frac_rotate j₀ (hj₀ ▸ fb)
  have len := GapMid.length_seg A pe ea
  refine ⟨p,_,pi,by omega,⟨A.take p,A.drop e,⟨GapMid.split3 A pe ea,hm,a,ha,full,by omega⟩,
    by rw [List.length_take]; omega⟩,full⟩

theorem common_guard (ax : (C).Axioms) {L R R' a u : Wd m} {q : ℕ}
    (o : OccAt C 58 (L++R) q u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    (big : 59*a.length ≤ u.length) (room : q+59*a.length ≤ L.length) :
    ∃ u', OccAt C 58 (L++R') q u' ∧ FracPower a u' ∧ 59*a.length ≤ u'.length := by
  let e := q+59*a.length
  have er : e ≤ (L++R').length := by simp only [List.length_append]; omega
  have sub := S71.fracPower_infix hf (show seg (L++R) q e <:+: u by
    rw [← occ_segment T o]; exact seg_sub _ le_rfl (by dsimp [e]; omega))
  rw [shared_segment (R' := R') room] at sub
  obtain ⟨p,w,pq,edge,ow,fw⟩ := extend_segment T ax ha (show q ≤ e by dsimp [e]; omega)
    er sub (by dsimp [e]; omega)
  have ep : p = q := by
    by_contra ne
    have sub2 := S71.fracPower_infix fw (show seg (L++R') p e <:+: w by
      rw [← occ_segment T ow]; exact seg_sub _ le_rfl edge)
    rw [shared_segment (R' := R) room] at sub2
    obtain ⟨t,z,tp,ez,oz,fz⟩ := extend_segment T ax ha (show p ≤ e by dsimp [e]; omega)
      (show e ≤ (L++R).length by simp only [List.length_append]; omega) sub2 (by dsimp [e]; omega)
    have ov := oz.overlap ax o (by omega) ha fz ha hf
    simp only [Nat.min_self] at ov
    change t+z.length < q+12*a.length at ov
    dsimp [e] at ez
    omega
  subst p
  exact ⟨w,ow,fw,by dsimp [e] at edge; omega⟩

private theorem end_before_twelve (ax : (C).Axioms) {A a u v : Wd m} {i q : ℕ}
    (o : OccAt C 58 A q u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    (l : OccAt C 58 A i v) (lt : i < q) : i+v.length < q+12*a.length := by
  obtain ⟨b,hb,fb,_⟩ := l.root
  have ov := l.overlap ax o lt hb fb ha hf
  change i+v.length < q+12*(min b.length a.length) at ov
  have := Nat.min_le_right b.length a.length
  omega

private theorem retained_block (ax : (C).Axioms) {L R a u : Wd m} {q e : ℕ}
    (o : OccAt C 58 (L++R) q u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    (big : 59*a.length ≤ u.length) (room : q+59*a.length ≤ L.length)
    (edge : e ≤ q+12*a.length) :
    ∃ F Z, (C).Sep F ∧ L.drop e = F ++ GapMid.pw a 11 ++ Z := by
  let i := q+12*a.length
  let j := q+59*a.length
  have f := S71.fracPower_infix hf (show seg (L++R) i j <:+: u by
    rw [← occ_segment T o]; exact seg_sub _ (by dsimp [i]; omega) (by dsimp [j]; omega))
  have eq : seg (L++R) i j = seg L i j := by
    rw [seg,seg,List.take_append_of_le_length (show j ≤ L.length from room)]
  rw [eq] at f
  obtain ⟨U,V,hUV⟩ := pow_infix_of_frac (K := 22) (ax.root_primitive a ha).length_pos f
    (by rw [GapMid.length_seg L (by dsimp [i,j]; omega) room]; dsimp [i,j]; omega)
  have lj := GapMid.split3 L (show i ≤ j by dsimp [i,j]; omega) room
  rw [← hUV,show 22=11+11 by decide,pw_add] at lj
  have eit : e ≤ (L.take i).length := by rw [List.length_take]; dsimp [i,j] at *; omega
  have leq : L = L.take i ++ (U ++ GapMid.pw a 11 ++ GapMid.pw a 11 ++ V ++ L.drop j) := by
    simpa only [List.append_assoc] using lj
  let F := (L.take i).drop e ++ U ++ GapMid.pw a 11
  refine ⟨F,V ++ L.drop j,⟨GapMid.pw a 11,a,ha,⟨11,List.infix_refl _⟩,
    ⟨(L.take i).drop e ++ U,[],by simp [F]⟩,by rw [length_pw]; rfl⟩,?_⟩
  conv_lhs => rw [leq,List.drop_append_of_le_length eit]
  simp [F,List.append_assoc]

private theorem guard_inX (ax : (C).Axioms) {L R a u : Wd m} {q : ℕ}
    (H : (C).WordHyp 58 (L++R)) (o : OccAt C 58 (L++R) q u)
    (ha : a ∈ (C).Root) (hf : FracPower a u) (room : q+59*a.length ≤ L.length) :
    ∀ j ∈ (TState.ofWord C 58 (L++R)).labels, j < q → InX C 58 (L++R) L j := by
  intro j hj lt
  obtain ⟨v,ov⟩ := OccAt.of_label ax H hj
  have small := end_before_twelve T ax o ha hf ov lt
  exact Blk.inX_of_occAt ax H ov (by omega)

private theorem phase_seg {A P u S : Wd m} {b : ℕ} (h : A=P++u++S) (hb : b ≤ u.length) :
    seg A P.length (P.length+b) = u.take b := by
  have e : A = P ++ u.take b ++ (u.drop b ++ S) := by
    rw [h]; simp only [List.append_assoc]; rw [← List.append_assoc (u.take b),List.take_append_drop]
  have z := GapMid.seg_eq e
  rwa [List.length_take,Nat.min_eq_left hb] at z

private theorem guard_tracks (ax : (C).Axioms) {L R R' u u' a : Wd m} {q : ℕ}
    (H : (C).WordHyp 58 (L++R)) (H' : (C).WordHyp 58 (L++R'))
    (o : OccAt C 58 (L++R) q u) (o' : OccAt C 58 (L++R') q u')
    (ha : a ∈ (C).Root) (hf : FracPower a u) (hf' : FracPower a u')
    (big : 59*a.length ≤ u.length) (big' : 59*a.length ≤ u'.length) (room : q+59*a.length ≤ L.length) :
    ∃ P x k₁ y S c x' k' y' S' c',
      (TState.ofWord C 58 (L++R)).Occ C q P x k₁ y S c ∧
      (TState.ofWord C 58 (L++R')).Occ C q P x' k' y' S' c' ∧
      c'.length = c.length ∧ (x++k₁++y).take c.length = (x'++k'++y').take c'.length := by
  obtain ⟨P,S,hl,hp⟩ := o
  obtain ⟨P',S',hl',hp'⟩ := o'
  have eh {V Q w Z : Wd m} (e : L++V = Q++w++Z) (start : Q.length=q) : Q=L.take q := by
    have h := congrArg (List.take q) e
    rw [List.take_append_of_le_length (by omega : q ≤ L.length),List.append_assoc,List.take_left' start] at h
    exact h.symm
  have eP := (eh hl.1 hp).trans (eh hl'.1 hp').symm
  subst P'
  obtain ⟨_,x,k₁,y,c,words,occ⟩ := TState.ofWord_occ_of_long ax H hl
  obtain ⟨_,x',k',y',c',words',occ'⟩ := TState.ofWord_occ_of_long ax H' hl'
  rw [hp] at occ occ'
  obtain ⟨_,hc,fc,_⟩ := occAux_data _ _ _ occ
  obtain ⟨_,hc',fc',_⟩ := occAux_data _ _ _ occ'
  rw [← words] at fc
  rw [← words'] at fc'
  have cl := ax.root_length_eq ha hc hf fc (by change 12*a.length ≤ _; omega)
  have cl' := ax.root_length_eq ha hc' hf' fc' (by change 12*a.length ≤ _; omega)
  refine ⟨P,x,k₁,y,S,c,x',k',y',S',c',occ,occ',cl'.trans cl.symm,?_⟩
  rw [← words,← words',cl,cl',← phase_seg hl.1 (show a.length ≤ u.length by omega),
    ← phase_seg hl'.1 (show a.length ≤ u'.length by omega)]
  exact shared_segment (by omega)

private theorem guard_side_dir (hn : 413 ≤ n) {L R R' a u u' : Wd m} {q : ℕ}
    (H : (C).WordHyp 58 (L++R)) (H' : (C).WordHyp 58 (L++R'))
    (s₁ : L++R ∈ S47.SCan C ((n:ℚ)-127)) (s₂ : L++R' ∈ S47.SCan C ((n:ℚ)-127))
    (o : OccAt C 58 (L++R) q u) (o' : OccAt C 58 (L++R') q u')
    (ha : a ∈ (C).Root) (hf : FracPower a u) (hf' : FracPower a u')
    (big : 59*a.length ≤ u.length) (big' : 59*a.length ≤ u'.length) (room : q+59*a.length ≤ L.length)
    (γ : List ℕ) (nd : γ.Nodup) (sub : ∀ c ∈ γ, c ∈ (TState.ofWord C 58 (L++R)).labels ∧ c ≤ q)
    (i : ℕ) (il : i ∈ (TState.ofWord C 58 (L++R)).labels) (iq : i < q) (z : Wd m) (B : ℕ) :
    (TState.ofWord C 58 (L++R)).Side C γ i z B → (TState.ofWord C 58 (L++R')).Side C γ i z B := by
  classical
  let s := TState.ofWord C 58 (L++R)
  let t := TState.ofWord C 58 (L++R')
  obtain ⟨ax,_,hSτ⟩ := RankR.hyps T (by omega) (by decide) (by omega)
  let K : TC.Std C := ⟨ax,H.S_pos,H.S_le,H.τ_le⟩
  have hs := TState.ofWord_invG ax H
  have ht := TState.ofWord_invG ax H'
  have snd := TState.ofWord_nodup ax H
  have tnd := TState.ofWord_nodup ax H'
  have sort := TState.ofWord_sorted ax H
  have sim := psim_ofWord ax H H'
  let W := s.labels.filter (· < q)
  have wd (j) (jw : j ∈ W) : j ∈ s.labels ∧ j < q := by simpa [W] using jw
  have iw : i ∈ W := by simp [W,il,iq,s]
  let ℓ := Nat.findGreatest (· ∈ W) q
  have last : ℓ ∈ W := Nat.findGreatest_spec iq.le iw
  have dom (j) (jw : j ∈ W) := guard_inX T ax H o ha hf room j (wd j jw).1 (wd j jw).2
  have bef (j) (jw : j ∈ W) (ne : j ≠ ℓ) : Before j ℓ s.labels :=
    (before_iff_lt _ sort (wd j jw).1 (wd ℓ last).1).mpr (lt_of_le_of_ne
      (Nat.le_findGreatest (wd j jw).2.le jw) ne)
  have ql := o.mem_labels ax H
  have ql' := o'.mem_labels ax H'
  have bq (j) (jw : j ∈ W) : Before j q s.labels :=
    (before_iff_lt _ sort (wd j jw).1 ql).mpr (wd j jw).2
  have inW (j) (jl : j ∈ s.labels) (le : j ≤ q) (ne : j ≠ q) : j ∈ W := by simp [W,jl,lt_of_le_of_ne le ne]
  intro side
  by_cases on : q ∈ γ
  · obtain ⟨P,x,k₁,y,S,c,x',k',y',S',c',oc,oc',eq,phase⟩ :=
      guard_tracks T ax H H' o o' ha hf hf' big big' room
    have short {A : Wd m} (scan : A ∈ S47.SCan C ((n:ℚ)-127))
        {Q x₀ k₀ y₀ Z b : Wd m} (occ : (TState.ofWord C 58 A).Occ C q Q x₀ k₀ y₀ Z b) :
        (x₀++k₀++y₀).length+(3*(C).S+2*(C).τ+1)*b.length ≤ (C).n*b.length := by
      obtain ⟨_,hr,fr,_⟩ := occAux_data _ _ _ occ
      have word := TState.occ_word occ
      rw [TState.ofWord_word] at word
      have bd := scan.2 b hr _ ⟨Q,Z,word.symm⟩ fr
      change _ + 56*b.length ≤ n*b.length
      exact_mod_cast (show ((x₀++k₀++y₀).length:ℚ)+56*b.length ≤ (n:ℚ)*b.length by nlinarith [bd])
    have perm := List.perm_cons_erase on
    apply (TState.side_perm ax H'.S_pos H'.S_le H'.τ_le ht perm nd).mpr
    refine clipped_exterior_sides K hSτ hs snd ht tnd sim ql' oc oc' eq phase (short s₂ oc') (short s₁ oc)
      (bounded_after_tester T hn H s₁ q) (bounded_after_tester T hn H' s₂ q) last
      (fun j jw => ⟨dom j jw,bq j jw⟩) bef (nd.erase q) ?_ iw
      ((TState.side_perm ax H.S_pos H.S_le H.τ_le hs perm nd).mp side)
    intro j hj
    have sj := sub j (List.mem_of_mem_erase hj)
    exact inW j sj.1 sj.2 (fun e => (not_mem_erase_self nd q) (e ▸ hj))
  · obtain ⟨P,x,k₁,y,S,c,oc⟩ := TState.occ_exists hs (wd ℓ last).1
    obtain ⟨_,x',k',y',S',c',oc',eq⟩ := sim.occ ℓ (dom ℓ last) _ _ _ _ _ _ oc
    obtain ⟨start,hl⟩ := TState.ofWord_occ ax H oc
    obtain ⟨_,hl'⟩ := TState.ofWord_occ ax H' oc'
    have earlier : OccAt C 58 (L++R) ℓ (x++k₁++y) := ⟨P,S,hl,start⟩
    have e := end_before_twelve T ax o ha hf earlier (wd ℓ last).2
    let e₀ := (P++(x++k₁++y)).length
    have ej : e₀ ≤ q+12*a.length := by dsimp [e₀]; rw [List.length_append,start]; omega
    obtain ⟨F,Z,sep,eb⟩ := retained_block T ax o ha hf big room ej
    have tail {R₁ w Z₁ : Wd m} (word : L++R₁=P++w++Z₁) (ee : w=x++k₁++y) :
        Z₁ = (F++[]) ++ (List.replicate (C).τ a).flatten ++ (Z++R₁) := by
      rw [Blk.drop_of_word word,ee,List.drop_append_of_le_length (show e₀ ≤ L.length by omega),eb]
      simp only [List.append_nil,RankR.ctxR_τ,GapMid.pw,List.append_assoc]
    exact Thin.side_dir K hSτ hs snd ht tnd (TState.ofWord_bounded ax H) (TState.ofWord_bounded ax H')
      sim dom last bef oc oc' ha sep (tail hl.1 rfl) (tail hl'.1 eq.symm) nd
      (fun j hj => inW j (sub j hj).1 (sub j hj).2 (fun ee => on (ee ▸ hj))) iw side

open RunCls LemFR

theorem old_winner_reaches (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (odd : n%2=1) (hn : 413 ≤ n) {L R R' a u : Wd m} {x h q : ℕ}
    (scan : L++R ∈ S47.SCan C ((n:ℚ)-127))
    (old : L++R' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can)
    (turn : x ∈ turnedX T (L++R)) (inter : h ∈ (TState.ofWord C 58 (L++R)).labels)
    (xh : x<h) (hq : h<q) (o : OccAt C 58 (L++R) q u)
    (ha : a ∈ (C).Root) (hf : FracPower a u)
    (big : 59*a.length ≤ u.length) (room : q+59*a.length ≤ L.length) :
    ∃ kind seq σ, (TState.ofWord C 58 (L++R)).Cand C (RankR.thr n 11) RankR.mSeq kind seq σ ∧
      seq[0]? = some x ∧ q ∈ seq := by
  classical
  let _ := RankR.fbOrd m
  have ax := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have H := wordHyp_Z T (by decide) (show ((n:ℚ)-127)+((7*11+4:ℕ):ℚ) ≤ n by push_cast; linarith) scan
  obtain ⟨H',fixed⟩ := FloorWide.W.N37.W.N37.S.GapMid.canon_data T dec hT odd (by decide) hn old
  have sOld := N37.S.P719.Can_sub_lam_H T (RankR.tieCR T) dec
    (N37.hyp_tieCRB T (by omega) (by omega) odd hT) old
  have floorQ : (413:ℚ) ≤ n := by exact_mod_cast hn
  have scan' : L++R' ∈ S47.SCan C ((n:ℚ)-127) := scan_mono (by push_cast; linarith) sOld
  obtain ⟨u',o',hf',big'⟩ := common_guard T ax o ha hf big room
  have gi := guard_inX T ax H o ha hf room
  have gi' := guard_inX T ax H' o' ha hf' room
  have labels j (le : j ≤ q) : j ∈ (TState.ofWord C 58 (L++R)).labels ↔ j ∈ (TState.ofWord C 58 (L++R')).labels := by
    rcases le.lt_or_eq with lt | rfl
    · exact ⟨fun j₁ => (Blk.inX_transfer ax H H' (gi j j₁ lt)).1,
        fun j₂ => (Blk.inX_transfer ax H' H (gi' j j₂ lt)).1⟩
    · exact ⟨fun _ => o'.mem_labels ax H',fun _ => o.mem_labels ax H⟩
  have agree := guard_side_dir T hn H H' scan scan' o o' ha hf hf' big big' room
  have agree' := guard_side_dir T hn H' H scan' scan o' o ha hf' hf big' big room
  have xl := turned_mem_labels T turn
  have sort := TState.ofWord_sorted ax H
  obtain ⟨y,sy,yh⟩ := succ_le_of_lt sort xl inter xh
  have yq : y < q := by omega
  obtain ⟨w₀,op⟩ := OccAt.of_label ax H xl
  have endp := end_before_twelve T ax o ha hf op (by omega : x < q)
  obtain ⟨P,S,lo,px⟩ := op
  obtain ⟨S',lo'⟩ := L519.longOcc_common_prefix (R' := R') lo (by omega)
  by_contra no
  have tr : ∀ kind seq σ, (TState.ofWord C 58 (L++R)).Cand C (RankR.thr n 11) RankR.mSeq kind seq σ →
      seq[0]? = some x → (TState.ofWord C 58 (L++R')).Cand C (RankR.thr n 11) RankR.mSeq kind seq σ := by
    intro kind seq σ cand head
    have size := cand.common.two
    have last : seq.getLast? = some (pt seq (seq.length-1)) := by
      rw [List.getLast?_eq_getElem?]; exact get_pt (by omega)
    apply candidate_before_guard ax H H' cand last (q := q) _ (o.mem_labels ax H) labels agree
    by_contra! final
    obtain ⟨i,ib,ie⟩ := exists_pt_of_between cand.common.consecutive sort (by omega)
      (o.mem_labels ax H) (by rw [pt_of_get head]; omega) final
    exact no ⟨kind,seq,σ,cand,head,ie ▸ S71c.pt_mem ib⟩
  have yi := LemFR.endIn_of_inX ax H (gi y (succOf_mem _ sy) yq)
  obtain ⟨W,T₁,T₂,loc⟩ := Seam5.prefix_loc_agree ax H H' sy yi (by
    intro γ nd sub i il le z b
    have sub' c (hc : c ∈ γ) := (sub c hc).2.trans yq.le
    have ii := lt_of_le_of_lt le yq
    exact ⟨agree γ nd (fun c hc => ⟨(sub c hc).1,sub' c hc⟩) i il ii z b,
      agree' γ nd (fun c hc => ⟨(labels c (sub' c hc)).mp (sub c hc).1,sub' c hc⟩) i
        ((labels i ii.le).mp il) ii z b⟩)
  obtain ⟨floor,_,_⟩ := RankR.thr_ok (show 4 ≤ 11 by decide) (show 32*11+14 ≤ n by omega)
  have tie : RankR.tieCR T (L++R') x = RankR.tieCR T (L++R) x :=
    Seam5.tieC_of_loc ax H H' loc floor tr lo lo' px
  have equiv := Seam5.canCfgW_of_loc ax H H' loc tr tie
  rw [fixed] at equiv
  exact List.not_mem_nil (equiv.mp turn)

end BurnsideOdd.CountEleven
