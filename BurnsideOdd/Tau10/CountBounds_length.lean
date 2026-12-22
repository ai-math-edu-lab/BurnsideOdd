import BurnsideOdd.LemH12XG

namespace BurnsideOdd.CountSource

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12 LemH12X

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

local notation "C" => RankR.ctxR T

local notation "outW" X => RankR.canRw T (RankR.tieCR T) X

theorem turned_input {X : Wd m} {E : ℕ ≃ ℕ} (hC : (C).Axioms)
    (HW : (C).WordHyp 53 (outW X)) (hc : Corresponds T X E)
    (HX : (C).WordHyp 53 X) (nd : (turnedX T X).Nodup)
    (live : ∀ x∈turnedX T X, CertM.LiveT T X x)
    {c : ℕ} {w a : Wd m} (hw : OccAt C 53 (outW X) c w)
    (ht : c∈reverseLabels T X E) (ha : a∈(C).Root) (hf : FracPower a w) {eL eR : ℕ}
    (hl : ∀ p, Adj T (outW X) p c → Allow T (outW X) (·∈reverseLabels T X E) p a eL)
    (hr : ∀ p, Adj T (outW X) c p → Allow T (outW X) (·∈reverseLabels T X E) p a eR) :
    ∃ x u b, E x=c ∧ OccAt C 53 X x u ∧ b∈(C).Root ∧ FracPower b u ∧ b.length=a.length ∧
      n*a.length < u.length+w.length+(20+eL+eR)*a.length := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  let σ := reverseLabels T X E
  have on : E x ∈ σ := List.mem_map_of_mem hx
  have cfg := reverse_cfg T hc nd live
  have lbl := (hc.mem _ (live _ hx)).2
  have ax := HW.sysAx hC
  obtain ⟨v,B,hv⟩ := ax.exists_side lbl (cfg.1.erase (E x))
  obtain ⟨hat,B',hh⟩ := ax.exists_side lbl cfg.1
  have bb := (ax.root lbl (cfg.1.erase (E x)) cfg.1 hv hh).1
  subst B'
  have sum := ((HW.sysQuant hC).compl lbl cfg.1 cfg.2 on hh hv).1
  obtain ⟨rb,_,upper⟩ := kept_bounds T hC HW (cfg.1.erase (E x))
    (fun d hd => List.mem_of_mem_erase hd) (not_mem_erase_self cfg.1 _) hw ha hf hv hl hr
  have empty := (hc.side _ nd live x (live _ hx) hat B).mpr hh
  rw [sdiff_self] at empty
  obtain ⟨u,ou⟩ := OccAt.of_label hC HX (live _ hx).1
  obtain ⟨P,S,ow,hp⟩ := ou
  have equal := RankCtx.side_nil_eq hC HX ow (hp ▸ empty)
  obtain ⟨b,hb,fb,_⟩ := ow.2.2
  have emptyAx := HX.sysAx hC
  have zero : (sysW T X).Cfg [] := ⟨by simp,by simp⟩
  have ob : OccAt C 53 X x u := ⟨P,S,ow,hp⟩
  have br := (kept_bounds T hC HX zero.1 (Tu:=fun _=>False) (by simp) (by simp) ob hb fb empty
    (eL:=0) (eR:=0) (fun _ _ ht => False.elim ht) (fun _ _ ht => False.elim ht)).1
  refine ⟨x,u,b,rfl,ob,hb,fb,br.symm.trans rb,?_⟩
  change n*B < v.length+hat.length+20*B at sum
  rw [rb,equal] at sum
  simp only [Nat.add_mul] at upper ⊢
  omega

theorem two_neighbors (dec : Wd m → Wd m → Dec10 m) (hk : 1≤k) (hn : 377≤n)
    (odd : n%2=1) (spec : T.toTower.RelSpecUpTo k)
    {A B A'' D B'' X L M R : Wd m}
    (inst : Inst T (RankR.tieCR T) dec A B A'' D B'')
    (anchor : AnchorD T 116 A'' D B'' X L M R)
    {E : ℕ ≃ ℕ} (corr : Corresponds T X E) (HX : (C).WordHyp 53 X)
    (HW : (C).WordHyp 53 (outW X)) (nd : (turnedX T X).Nodup)
    (live : ∀ x∈turnedX T X, CertM.LiveT T X x)
    {f l g r s : ℕ} {w a : Wd m}
    (fl : Adj T (outW X) f l) (lg : Adj T (outW X) l g)
    (gr : Adj T (outW X) g r) (rs : Adj T (outW X) r s)
    (off : g∉reverseLabels T X E) (onL : l∈reverseLabels T X E) (onR : r∈reverseLabels T X E)
    (of' : OccAt C 53 (outW X) f w) (ol : OccAt C 53 (outW X) l w)
    (or' : OccAt C 53 (outW X) r w) (os : OccAt C 53 (outW X) s w)
    (ha : a∈(C).Root) (fw : FracPower a w) : 96*a.length<w.length := by
  by_contra! small
  have ax := (RankR.hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨x,u,b,ex,ox,hb,fu,bl,bu⟩ := turned_input T ax HW corr HX nd live ol onL ha fw
    (eL:=11) (eR:=0)
    (fun d h => by
      obtain rfl := h.left_unique T fl
      exact allow_same T (fun _ h' => h'.unique of') ha fw le_rfl)
    (fun d h => by obtain rfl := h.right_unique T lg; exact allow_not T off)
  obtain ⟨y,v,c,ey,oy,hc,fv,cl,bv⟩ := turned_input T ax HW corr HX nd live or' onR ha fw
    (eL:=0) (eR:=11)
    (fun d h => by obtain rfl := h.left_unique T gr; exact allow_not T off)
    (fun d h => by
      obtain rfl := h.right_unique T rs
      exact allow_same T (fun _ h' => h'.unique os) ha fw le_rfl)
  have nb : n*b.length<u.length+136*b.length := by rw [bl]; omega
  have nc : n*c.length<v.length+136*c.length := by rw [cl]; omega
  have neq : x≠y := by
    intro e; rw [e,ey] at ex
    have := lg.1
    have := gr.1
    omega
  rcases lt_or_gt_of_ne neq with lt|lt
  · exact CntBaseF.neartop_eqlen T hk (by decide) (by omega) odd spec dec (by omega) inst anchor
      lt ox hb fu nb oy hc fv nc (cl.trans bl.symm)
  · exact CntBaseF.neartop_eqlen T hk (by decide) (by omega) odd spec dec (by omega) inst anchor
      lt oy hc fv nc ox hb fu nb (bl.trans cl.symm)

end BurnsideOdd.CountSource
