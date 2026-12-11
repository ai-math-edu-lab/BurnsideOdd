import BurnsideOdd.Tau11.CertificateReserve
import BurnsideOdd.Tau11.CertificateMain

namespace BurnsideOdd.CountEleven
open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12 LemH12X LemF12
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
local notation "C" => RankR.ctxR T
local notation "outW" X => RankR.canRw T (RankR.tieCR T) X

theorem root_read {W u a : Wd m} {c : ℕ} (ax : (C).Axioms) (H : (C).WordHyp 58 W)
    (o : OccAt C 58 W c u) (ha : a ∈ (C).Root) (hf : FracPower a u) :
    (sysW T W).rootOf c=a.length := by
  let Y := sysW T W
  have lbl := o.mem_labels ax H
  have nil : Y.Cfg [] := ⟨List.nodup_nil,by simp⟩
  have yAx : Y.Ax := H.sysAx ax
  obtain ⟨z,B,side⟩ := yAx.exists_side lbl nil.1
  rw [SideSys.root_eq yAx lbl nil side]
  exact (kept_bounds T ax H nil.1 (Tu := fun _ => False) (by simp) (by simp) o ha hf side
    (eL := 0) (eR := 0) (fun _ _ ht => False.elim ht) (fun _ _ ht => False.elim ht)).1

theorem recovered_source (hn : 413 ≤ n) {X u a : Wd m} {E : ℕ ≃ ℕ}
    (scan : X ∈ S47.SCan C ((n:ℚ)-127)) (hE : PosCorr T X E) {c : ℕ}
    (o : OccAt C 58 (outW X) c u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    (reserve : ∀ γ, (sysW T (outW X)).Cfg γ → 80*a.length < (sysW T (outW X)).slen c γ) :
    ∃ x w b, CertM.LiveAT T X x ∧ CertM.LiveT T X x ∧ E x=c ∧ OccAt C 58 X x w ∧
      b ∈ (C).Root ∧ FracPower b w ∧ b.length=a.length ∧ 80*b.length<w.length := by
  have ax := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have HR : CertM.RunWordHyp C 58 (RankR.thr n 11) RankR.mSeq (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by decide) (by omega) (RankR.tieCR T) scan
  have H := HR.self
  have HW := HR.canR
  have wy : (sysW T (outW X)).Ax := HW.sysAx ax
  have xy : (sysW T X).Ax := H.sysAx ax
  have nd := canCfgW_nodup ax H (RankR.thr n 11) RankR.mSeq (RankR.tieCR T X)
  have wins := fun j (h : j ∈ turnedX T X) => CertM.live_turned_tower T (by decide) (by omega) (RankR.tieCR T) scan h (turnedX T X).length
  have corr : Corresponds T X E := by simpa only [List.take_length] using hE.1
  have rcfg := reverse_cfg T corr nd wins
  have lbl := o.mem_labels ax HW
  have root := root_read T ax HW o ha hf
  have rev γ (cfg : (sysW T (outW X)).Cfg γ) z B (side : (TState.ofWord C 58 (outW X)).Side C γ c z B) :
      80*B < z.length := by
    have sz := reserve γ cfg
    rw [SideSys.slen_eq wy lbl cfg side] at sz
    have be : B=a.length := (SideSys.root_eq wy lbl cfg side).symm.trans root
    simpa only [be] using sz
  obtain ⟨x,lx,eq⟩ := live_of_persistent T (by decide) hn scan hE (y := c) ⟨lbl,by
    intro γ ng sub z B side
    have := rev γ ⟨ng,fun j hj => rcfg.2 j (sub j hj)⟩ z B side
    omega⟩
  subst c
  obtain ⟨high,la⟩ := Certificate.forward_reserve ax H nd corr wins lx rev
  obtain ⟨w,ow⟩ := OccAt.of_label ax H (corr.mem x lx).1
  obtain ⟨b,hb,fb,_⟩ := ow.root
  have rootX := root_read T ax H ow hb fb
  have nil : (sysW T X).Cfg [] := ⟨List.nodup_nil,by simp⟩
  obtain ⟨z,B,side⟩ := xy.exists_side (corr.mem x lx).1 nil.1
  have ss := (corr.side (turnedX T X) nd wins x lx z B)
  rw [LemH12X.sdiff_self] at ss
  have rz := (SideSys.root_eq wy lbl rcfg (ss.mp side)).symm.trans root
  have rx := (SideSys.root_eq xy (corr.mem x lx).1 nil side).symm.trans rootX
  have hsz := high [] nil.1 (by simp) z B side
  obtain ⟨P,S,hocc,hp⟩ := ow
  rw [← hp] at side
  have zeq := RankCtx.side_nil_eq ax H hocc side
  have lens := congrArg List.length zeq
  exact ⟨x,w,b,la,lx,rfl,⟨P,S,hocc,hp⟩,hb,fb,rx.symm.trans rz,by omega⟩

theorem first_or_last_visible (ax : (C).Axioms) {X L Mid R w₁ w₂ w₃ a b : Wd m}
    {i j k : ℕ} (hw : X=L++Mid++R)
    (form : (∀ c ∈ (C).Root, ¬ (List.replicate 11 c).flatten <:+: Mid) ∨ P719a.MidForm C Mid)
    (o₁ : OccAt C 58 X i w₁) (o₂ : OccAt C 58 X j w₂) (o₃ : OccAt C 58 X k w₃)
    (ij : i<j) (jk : j<k) (ha : a ∈ (C).Root) (hb : b ∈ (C).Root)
    (f₂ : FracPower a w₂) (f₃ : FracPower b w₃) (ba : b.length=a.length)
    (big₁ : 80*b.length<w₁.length) (big₃ : 80*b.length<w₃.length) :
    i+59*b.length≤L.length ∨ X.length-(k+w₃.length)+59*b.length≤R.length := by
  have len := congrArg List.length hw
  simp only [List.length_append] at len
  have e := o₃.end_le
  by_contra! nn
  have l₁ : L.length ≤ i+w₁.length := by omega
  have r₃ : k ≤ L.length+Mid.length := by omega
  rcases form with free | mid
  · have le := o₁.lt_end ax (show (C).τ+1≤58 by change 12≤58; decide) o₂ ij
    have le' := o₂.lt_end ax (show (C).τ+1≤58 by change 12≤58; decide) o₃ jk
    have h := Cnt8.meet2_free T ax hw free {i,j,k} (by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨_,o₁,l₁,by omega⟩
      · exact ⟨_,o₂,by omega,by omega⟩
      · exact ⟨_,o₃,by omega,r₃⟩)
    simp [ij.ne,jk.ne,(ij.trans jk).ne] at h
  · have := Certificate.old_suffix T ax hw mid o₁ o₂ o₃ ij jk l₁ r₃ ha hb f₂ f₃ ba big₃
    omega

end BurnsideOdd.CountEleven
