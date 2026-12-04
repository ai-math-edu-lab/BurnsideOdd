import BurnsideOdd.Sp12YSites

namespace BurnsideOdd.Sp12Y

open RankCtx RankR Ind S71d GapMid RunCls Sp12C Sp12X

variable {m n : ℕ}

structure ThreePieces (m : ℕ) where
  a : Wd m
  b : Wd m
  c : Wd m

def clipThree (A B C : Wd m) (i j : ℕ) : ThreePieces m :=
  ⟨seg A i j,seg B (i-A.length) (j-A.length),
    seg C (i-(A.length+B.length)) (j-(A.length+B.length))⟩

theorem clipThree_spell (A B C : Wd m) {i j : ℕ} (ij : i≤j) :
    let t := clipThree A B C i j
    seg (A++B++C) i j=t.a++t.b++t.c := by
  simp only [clipThree,seg_concat _ _ ij,List.length_append]

private def wholeSlot {W : Wd m} {F : Wd m → Prop} (ok : F W) : Slot F W :=
  ⟨0,W.length,Nat.zero_le _,le_rfl,by simpa [seg] using ok⟩

private def emptyRun (W : Wd m) : Slot P719a.Lr W :=
  ⟨0,0,le_rfl,Nat.zero_le _,by simpa [seg] using (P719a.lr_nil (m:=m))⟩

private theorem periodOnly {C : RankCtx (Fin m × Bool)} {W : Wd m} (hp : PeriodSlot C W) :
    Cover C W 1 0 :=
  ⟨fun _ => wholeSlot hp,Fin.elim0,fun _ hx => Or.inl ⟨0,Nat.zero_le _,hx⟩⟩

private theorem paddedPeriod {C : RankCtx (Fin m × Bool)} {W : Wd m} (hp : PeriodSlot C W) :
    Cover C W 1 1 :=
  ⟨fun _ => wholeSlot hp,fun _ => emptyRun W,fun _ hx => Or.inl ⟨0,Nat.zero_le _,hx⟩⟩

private theorem onlyRun {C : RankCtx (Fin m × Bool)} {W : Wd m} (hr : P719a.Lr W) :
    Cover C W 0 1 :=
  ⟨Fin.elim0,fun _ => wholeSlot hr,fun _ hx => Or.inr ⟨0,Nat.zero_le _,hx⟩⟩

private theorem left_cover {C : RankCtx (Fin m × Bool)} {F D A : Wd m}
    (root : ∃ c, c∈C.Root) (fp : PeriodSlot C F) (dr : P719a.Lr D)
    (short : S47.Short C 63 A) (sites : TerminalSites C A (F=[] ∧ D=[]) True) :
    Cover C (F++D++A) 2 3 := by
  obtain ⟨P,U,S,word,hp,hu,hs,off,_⟩ := terminal_sites_spell root short sites
  by_cases lost : F=[] ∧ D=[]
  · obtain ⟨rfl,rfl⟩ := lost
    simpa only [List.nil_append,word] using (((paddedPeriod hp).append (onlyRun hu)).append (paddedPeriod hs))
  · have e := off lost
    rw [word,e,List.nil_append]
    simpa only [List.append_assoc] using ((((paddedPeriod fp).append (onlyRun dr)).append (onlyRun hu)).append (periodOnly hs))

private theorem right_cover {C : RankCtx (Fin m × Bool)} {A D F : Wd m}
    (root : ∃ c, c∈C.Root) (fp : PeriodSlot C F) (dr : P719a.Lr D)
    (short : S47.Short C 63 A) (sites : TerminalSites C A True (F=[] ∧ D=[])) :
    Cover C (A++D++F) 2 3 := by
  obtain ⟨P,U,S,word,hp,hu,hs,_,off⟩ := terminal_sites_spell root short sites
  by_cases lost : F=[] ∧ D=[]
  · obtain ⟨rfl,rfl⟩ := lost
    simpa only [List.append_nil,word] using (((paddedPeriod hp).append (onlyRun hu)).append (paddedPeriod hs))
  · rw [word,off lost,List.append_nil]
    exact ((((periodOnly hp).append (onlyRun hu)).append (onlyRun dr)).append (paddedPeriod fp))

variable {T : TowerFull m n 12 0 (1 : ℕ∞)} {A' E B' V : Wd m} {q : ℕ}

noncomputable def leftPieces (g : RankPlacement T A' E B' V q) : ThreePieces m :=
  clipThree (seg (Cw T (T.dec 1) A' E B') (min q g.s) g.s) g.D₀
    (seg g.L g.pp g.qq) g.fromCut g.toCut

noncomputable def rightPieces (g : RankPlacement T A' E B' V q) : ThreePieces m :=
  clipThree (seg g.R (g.pp-(g.L.length+(g.d++g.f++g.e).length))
    (g.qq-(g.L.length+(g.d++g.f++g.e).length))) g.D₁
    (seg (Cw T (T.dec 1) A' E B') g.t (max (q+12*V.length) g.t))
    (g.fromCut-(g.leftText.length+g.midText.length)) (g.toCut-(g.leftText.length+g.midText.length))

def RawTerminalSites (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 12 1) {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm},
    Pre s.val (tieCR s.val) (s.val.dec 1) A B A' E B' V a₀ a₁ G kr mm 12 pre suf →
    ProdInst s.val (s.val.dec 1) A' E B' → (13≤mm ∨ Tight s.val V) →
    let placements := RankPlacement s.val A' E B' V (q0 s.val (s.val.dec 1) A' E B' pre)
    Nonempty placements → ∃ g : placements,
      TerminalSites (ctxR s.val) (leftPieces g).c ((leftPieces g).a=[] ∧ (leftPieces g).b=[]) True ∧
      TerminalSites (ctxR s.val) (rightPieces g).a True ((rightPieces g).c=[] ∧ (rightPieces g).b=[])

theorem terminalArmCovers_of_sites (hn : 449≤n) (sites : RawTerminalSites m n) : TerminalArmCovers m n := by
  intro s A B A' E B' V a₀ a₁ G pre suf kr mm h prod mark placements pl
  obtain ⟨g,ls,rs⟩ := sites s h prod mark pl
  let q := q0 s.val (s.val.dec 1) A' E B' pre
  let C := Cw s.val (s.val.dec 1) A' E B'
  let t := q+12*V.length
  let l := leftPieces g
  let r := rightPieces g
  have ij : g.fromCut ≤ g.toCut := by unfold RankPlacement.fromCut RankPlacement.toCut;omega
  have leq : g.leftPart=l.a++l.b++l.c := clipThree_spell _ _ _ ij
  have req : g.rightPart=r.a++r.b++r.c := clipThree_spell _ _ _ (Nat.sub_le_sub_right ij _)
  obtain ⟨_,_,_,_,_,_,_,dl,dr,fl,fr,_⟩ := g.cut
  have root : ∃ c, c∈(ctxR s.val).Root := ⟨_,h.2.2.1.1⟩
  have nil : PeriodSlot (ctxR s.val) [] := ⟨_,h.2.2.1.1,0,List.nil_infix⟩
  have leftF : PeriodSlot (ctxR s.val) (seg C (min q g.s) g.s) := by
    by_cases e : q<g.s
    · rw [min_eq_left e.le];exact fl e
    · rw [min_eq_right (by omega : g.s≤q),seg_empty _ le_rfl];exact nil
  have rightF : PeriodSlot (ctxR s.val) (seg C g.t (max t g.t)) := by
    by_cases e : g.t≤t
    · rw [max_eq_left e];exact fr e
    · rw [max_eq_right (by omega : t≤g.t),seg_empty _ le_rfl];exact nil
  have subP {U W : Wd m} (hp : PeriodSlot (ctxR s.val) W) (sub : U <:+: W) : PeriodSlot (ctxR s.val) U := by
    obtain ⟨c,hc,f⟩ := hp
    exact ⟨c,hc,S47.frac_sub f sub⟩
  have allShort := stream_short s.val hn h (GapMid.pw V 12) ⟨12,List.infix_refl _⟩
  obtain ⟨win,len⟩ := pre_window s.val h
  have spell := g.spell win len
  rw [leq,req] at spell
  have liftShort {W : Wd m} (sub : W <:+: GapMid.pw V 12) : S47.Short (ctxR s.val) 63 W :=
    fun c hc z hz f => allShort c hc z (hz.trans sub) f
  have lsub : l.c <:+: GapMid.pw V 12 := by
    rw [spell]
    exact (List.suffix_append _ _).isInfix.trans ((List.prefix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix)
  have rsub : r.a <:+: GapMid.pw V 12 := by
    rw [spell]
    exact ((List.prefix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix).trans (List.suffix_append _ _).isInfix
  refine ⟨g,leq ▸ left_cover root (subP leftF (seg_infix ..)) (P719a.lr_infix dl (seg_infix ..)) (liftShort lsub) ls,
    req ▸ right_cover root (subP rightF (seg_infix ..)) (P719a.lr_infix dr (seg_infix ..)) (liftShort rsub) rs⟩

end BurnsideOdd.Sp12Y
