import BurnsideOdd.Tau10.ShiftCount_triple
import BurnsideOdd.Tau10.CountBounds_length

namespace BurnsideOdd.ShiftCount

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12 LemH12X LemF12 CertM

section Generic

variable {α : Type*}

theorem forward_reserve10 {C : RankCtx α} (ax : C.Axioms) {X W : List α}
    (HX : C.WordHyp 53 X) {σ : List ℕ} (nd : σ.Nodup) {E : ℕ ≃ ℕ} {live : ℕ → Prop}
    (corr : Corr C 53 X σ W E live) (win : ∀ x ∈ σ, live x) {x : ℕ} (hx : live x)
    (rev : ∀ γ, ((TState.ofWord C 53 W).sys C).Cfg γ →
      ∀ z b, (TState.ofWord C 53 W).Side C γ (E x) z b → 73*b < z.length) :
    (∀ δ : List ℕ, δ.Nodup → (∀ t ∈ δ, t ∈ σ) →
      ∀ z b, (TState.ofWord C 53 X).Side C δ x z b → 73*b < z.length) ∧ LiveA C 53 X σ x := by
  have key : ∀ δ : List ℕ, δ.Nodup → (∀ t ∈ δ, t ∈ σ) →
      ∀ z b, (TState.ofWord C 53 X).Side C δ x z b → 73*b < z.length := by
    intro δ nδ sub z b side
    let γ := CertM.sdiff σ δ
    have nγ : γ.Nodup := sdiff_nodup nd nδ
    have inσ : ∀ a ∈ γ, a ∈ σ := by
      intro a ha
      rcases mem_sdiff.mp ha with h | h
      · exact h.1
      · exact sub _ h.1
    have gl := fun a (ha : a ∈ γ) => win _ (inσ a ha)
    have perm : δ.Perm (CertM.sdiff σ γ) := by
      apply (List.perm_ext_iff_of_nodup nδ (sdiff_nodup nd nγ)).mpr
      intro a
      simp only [γ,mem_sdiff]
      tauto
    have side' := (TState.side_perm ax HX.S_pos HX.S_le HX.τ_le (TState.ofWord_invG ax HX) perm nδ).mp side
    have mapped : ((TState.ofWord C 53 W).sys C).Cfg (γ.map E) := by
      refine ⟨nγ.map E.injective,?_⟩
      intro a ha
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      exact (corr.mem t (gl t ht)).2
    exact rev _ mapped z b ((corr.side γ nγ gl x hx z b).mp side')
  exact ⟨key,(corr.mem x hx).1,fun δ nδ sub z b side => by have := key δ nδ sub z b side; omega⟩

end Generic

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

local notation "C" => RankR.ctxR T

local notation "outW" X => RankR.canRw T (RankR.tieCR T) X

theorem root_read10 {W u a : Wd m} {c : ℕ} (ax : (C).Axioms) (H : (C).WordHyp 53 W)
    (o : OccAt C 53 W c u) (ha : a ∈ (C).Root) (hf : FracPower a u) :
    (sysW T W).rootOf c=a.length := by
  let Y := sysW T W
  have lbl := o.mem_labels ax H
  have nil : Y.Cfg [] := ⟨List.nodup_nil,by simp⟩
  have yAx : Y.Ax := H.sysAx ax
  obtain ⟨z,B,side⟩ := yAx.exists_side lbl nil.1
  rw [SideSys.root_eq yAx lbl nil side]
  exact (kept_bounds T ax H nil.1 (Tu := fun _ => False) (by simp) (by simp) o ha hf side
    (eL := 0) (eR := 0) (fun _ _ ht => False.elim ht) (fun _ _ ht => False.elim ht)).1

theorem recovered_source10 (hn : 377 ≤ n) {X u a : Wd m} {E : ℕ ≃ ℕ}
    (scan : X ∈ S47.SCan C ((n:ℚ)-116)) (hE : PosCorr T X E) {c : ℕ}
    (o : OccAt C 53 (outW X) c u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    (reserve : ∀ γ, (sysW T (outW X)).Cfg γ → 73*a.length < (sysW T (outW X)).slen c γ) :
    ∃ x w b, CertM.LiveAT T X x ∧ CertM.LiveT T X x ∧ E x=c ∧ OccAt C 53 X x w ∧
      b ∈ (C).Root ∧ FracPower b w ∧ b.length=a.length ∧
      w.length = (sysW T (outW X)).slen c (reverseLabels T X E) := by
  have ax := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have HR : CertM.RunWordHyp C 53 (RankR.thr n 10) RankR.mSeq (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by decide) (by omega) (RankR.tieCR T) scan
  have H := HR.self
  have HW := HR.canR
  have wy : (sysW T (outW X)).Ax := HW.sysAx ax
  have xy : (sysW T X).Ax := H.sysAx ax
  have nd := canCfgW_nodup ax H (RankR.thr n 10) RankR.mSeq (RankR.tieCR T X)
  have wins := fun j (h : j ∈ turnedX T X) => CertM.live_turned_tower T (by decide) (by omega) (RankR.tieCR T) scan h (turnedX T X).length
  have corr : Corresponds T X E := by simpa only [List.take_length] using hE.1
  have rcfg := reverse_cfg T corr nd wins
  have lbl := o.mem_labels ax HW
  have root := root_read10 T ax HW o ha hf
  have rev γ (cfg : (sysW T (outW X)).Cfg γ) z B (side : (TState.ofWord C 53 (outW X)).Side C γ c z B) :
      73*B < z.length := by
    have sz := reserve γ cfg
    rw [SideSys.slen_eq wy lbl cfg side] at sz
    have be : B=a.length := (SideSys.root_eq wy lbl cfg side).symm.trans root
    simpa only [be] using sz
  obtain ⟨x,lx,eq⟩ := live_of_persistent T (by decide) hn scan hE (y := c) ⟨lbl,by
    intro γ ng sub z B side
    have := rev γ ⟨ng,fun j hj => rcfg.2 j (sub j hj)⟩ z B side
    omega⟩
  subst c
  obtain ⟨high,la⟩ := forward_reserve10 ax H nd corr wins lx rev
  obtain ⟨w,ow⟩ := OccAt.of_label ax H (corr.mem x lx).1
  obtain ⟨b,hb,fb,_⟩ := ow.root
  have rootX := root_read10 T ax H ow hb fb
  have nil : (sysW T X).Cfg [] := ⟨List.nodup_nil,by simp⟩
  obtain ⟨z,B,side⟩ := xy.exists_side (corr.mem x lx).1 nil.1
  have ss := (corr.side (turnedX T X) nd wins x lx z B)
  rw [LemH12X.sdiff_self] at ss
  have rz := (SideSys.root_eq wy lbl rcfg (ss.mp side)).symm.trans root
  have rx := (SideSys.root_eq xy (corr.mem x lx).1 nil side).symm.trans rootX
  have sl := SideSys.slen_eq wy lbl rcfg (ss.mp side)
  obtain ⟨P,S,hocc,hp⟩ := ow
  rw [← hp] at side
  have zeq := RankCtx.side_nil_eq ax H hocc side
  have lens := congrArg List.length zeq
  exact ⟨x,w,b,la,lx,rfl,⟨P,S,hocc,hp⟩,hb,fb,rx.symm.trans rz,by rw [sl]; exact lens.symm⟩

set_option maxHeartbeats 3200000 in
theorem source74 (dec : Wd m → Wd m → Dec10 m) (hk : 1≤k) (hn : 377≤n) (odd : n%2=1)
    (spec : T.toTower.RelSpecUpTo k)
    {A B A'' D B'' X L₀ Mm R₀ : Wd m}
    (inst : Inst T (RankR.tieCR T) dec A B A'' D B'')
    (anchor : AnchorD T 116 A'' D B'' X L₀ Mm R₀)
    (scan : X ∈ S47.SCan C ((n:ℚ)-116)) (scanW : (outW X) ∈ S47.SCan C ((n:ℚ)/2+31))
    {E : ℕ ≃ ℕ} (hE : PosCorr T X E)
    {p v M j : ℕ} {u a : Wd m}
    (oc : ∀ i, i<M → OccAt C 53 (outW X) (p+i*v) u)
    (su : ∀ i, i+1<M → succOf (p+i*v) (sysW T (outW X)).labels = some (p+(i+1)*v))
    (ha : a ∈ (C).Root) (hf : FracPower a u) (big : 74*a.length < u.length)
    (j2 : 2 ≤ j) (jM : j+2 < M)
    (reserve : ∀ γ, (sysW T (outW X)).Cfg γ → 73*a.length < (sysW T (outW X)).slen (p+j*v) γ) :
    ∃ x w b, CertM.LiveAT T X x ∧ CertM.LiveT T X x ∧ E x=p+j*v ∧ OccAt C 53 X x w ∧
      b ∈ (C).Root ∧ FracPower b w ∧ b.length=a.length ∧ 74*b.length < w.length := by
  have ax := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have HR : CertM.RunWordHyp C 53 (RankR.thr n 10) RankR.mSeq (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by decide) (by omega) (RankR.tieCR T) scan
  have HX := HR.self
  have HW := HR.canR
  have nd := canCfgW_nodup ax HX (RankR.thr n 10) RankR.mSeq (RankR.tieCR T X)
  have wins := fun t (h : t ∈ turnedX T X) => CertM.live_turned_tower T (by decide) (by omega) (RankR.tieCR T) scan h (turnedX T X).length
  have corr : Corresponds T X E := by simpa only [List.take_length] using hE.1
  obtain ⟨x,w,b,la,lx,ex,ow,hb,fb,bl,wl⟩ := recovered_source10 T hn scan hE (oc j (by omega)) ha hf reserve
  refine ⟨x,w,b,la,lx,ex,ow,hb,fb,bl,?_⟩
  rw [wl, bl]
  let σ := reverseLabels T X E
  let Y := sysW T (outW X)
  have wy : Y.Ax := HW.sysAx ax
  have rcfg : Y.Cfg σ := reverse_cfg T corr nd wins
  let f (i : ℕ) := p+i*v
  have adj (i) (h : i+1<M) : Adj T (outW X) (f i) (f (i+1)) := LemH12X.succ_adj T ax HW (su i h)
  show 74*a.length < Y.slen (f j) σ
  have sl : succOf (f (j-1)) Y.labels = some (f j) := by
    simpa [f, show j-1+1=j by omega] using su (j-1) (by omega)
  have sr : succOf (f j) Y.labels = some (f (j+1)) := su j (by omega)
  have oL : OccAt C 53 (outW X) (f (j-1)) u := oc (j-1) (by omega)
  have oG : OccAt C 53 (outW X) (f j) u := oc j (by omega)
  have oR : OccAt C 53 (outW X) (f (j+1)) u := oc (j+1) (by omega)
  obtain ⟨rb,left,right⟩ := face_bounds T hn HW sl sr oL oG oR ha hf
  have bpos := (ax.root_primitive a ha).length_pos
  have nb := Nat.mul_le_mul_right a.length hn
  by_cases on : f j ∈ σ
  · have h := reserve_on wy bpos sl sr rb (show Y.Quant n 21 20 from HW.sysQuant ax) left right
      (base_read T hn HW scanW oG ha hf) rcfg on
    omega

  have aL : Adj T (outW X) (f (j-1)) (f j) := by simpa [show j-1+1=j by omega] using adj (j-1) (by omega)
  have aR : Adj T (outW X) (f j) (f (j+1)) := adj j (by omega)
  have aLL : Adj T (outW X) (f (j-2)) (f (j-1)) := by simpa [show j-2+1=j-1 by omega] using adj (j-2) (by omega)
  have aRR : Adj T (outW X) (f (j+1)) (f (j+2)) := adj (j+1) (by omega)
  have oLL : OccAt C 53 (outW X) (f (j-2)) u := oc (j-2) (by omega)
  have oRR : OccAt C 53 (outW X) (f (j+2)) u := oc (j+2) (by omega)
  have glab := oG.mem_labels ax HW
  obtain ⟨z,B,hz⟩ := wy.exists_side glab rcfg.1
  have zl := SideSys.slen_eq wy glab rcfg hz
  rw [zl]

  have ceiling {y : ℕ} {t c' : Wd m} (oy : OccAt C 53 X y t) (hc' : c' ∈ (C).Root)
      (fc : FracPower c' t) : t.length+116*c'.length ≤ n*c'.length := by
    obtain ⟨P,S,hocc,_⟩ := oy
    have bd := scan.2 c' hc' t ⟨P,S,hocc.1.symm⟩ fc
    exact_mod_cast (show (t.length : ℚ)+116*c'.length ≤ (n:ℚ)*c'.length by nlinarith [bd])
  have oneL (hL : f (j-1) ∈ σ) : 85*a.length < u.length := by
    obtain ⟨y,t,c',_,oy,hc',fc,cl,bound⟩ := CountSource.turned_input T ax HW corr HX nd wins oL hL ha hf
      (eL := 11) (eR := 0)
      (fun d h => by
        obtain rfl := h.left_unique T aLL
        exact allow_same T (fun _ h' => h'.unique oLL) ha hf le_rfl)
      (fun d h => by obtain rfl := h.right_unique T aL; exact allow_not T on)
    have cap := ceiling oy hc' fc
    rw [cl] at cap
    omega
  have oneR (hR : f (j+1) ∈ σ) : 85*a.length < u.length := by
    obtain ⟨y,t,c',_,oy,hc',fc,cl,bound⟩ := CountSource.turned_input T ax HW corr HX nd wins oR hR ha hf
      (eL := 0) (eR := 11)
      (fun d h => by obtain rfl := h.left_unique T aR; exact allow_not T on)
      (fun d h => by
        obtain rfl := h.right_unique T aRR
        exact allow_same T (fun _ h' => h'.unique oRR) ha hf le_rfl)
    have cap := ceiling oy hc' fc
    rw [cl] at cap
    omega
  have pair (hL : f (j-1) ∈ σ) (hR : f (j+1) ∈ σ) : 96*a.length < u.length :=
    CountSource.two_neighbors T dec hk hn odd spec inst anchor corr HX HW nd wins aLL aL aR aRR
      on hL hR oLL oL oR oRR ha hf
  have kept (eL eR : ℕ)
      (hL : ∀ d, Adj T (outW X) d (f j) → Allow T (outW X) (· ∈ σ) d a eL)
      (hR : ∀ d, Adj T (outW X) (f j) d → Allow T (outW X) (· ∈ σ) d a eR) :
      u.length ≤ z.length + (eL + eR) * a.length :=
    (kept_bounds T ax HW rcfg.1 (Tu := (· ∈ σ)) (fun _ h => h) on oG ha hf hz hL hR).2.1
  have sameL : ∀ d, Adj T (outW X) d (f j) → Allow T (outW X) (· ∈ σ) d a 11 := fun d h => by
    obtain rfl := h.left_unique T aL
    exact allow_same T (fun _ h' => h'.unique oL) ha hf le_rfl
  have sameR : ∀ d, Adj T (outW X) (f j) d → Allow T (outW X) (· ∈ σ) d a 11 := fun d h => by
    obtain rfl := h.right_unique T aR
    exact allow_same T (fun _ h' => h'.unique oR) ha hf le_rfl
  by_cases hL : f (j-1) ∈ σ <;> by_cases hR : f (j+1) ∈ σ
  · have c := kept 11 11 sameL sameR
    have := pair hL hR
    omega
  · have c := kept 11 0 sameL (fun d h => by obtain rfl := h.right_unique T aR; exact allow_not T hR)
    have := oneL hL
    omega
  · have c := kept 0 11 (fun d h => by obtain rfl := h.left_unique T aL; exact allow_not T hL) sameR
    have := oneR hR
    omega
  · have c := kept 0 0 (fun d h => by obtain rfl := h.left_unique T aL; exact allow_not T hL)
      (fun d h => by obtain rfl := h.right_unique T aR; exact allow_not T hR)
    omega

end BurnsideOdd.ShiftCount
