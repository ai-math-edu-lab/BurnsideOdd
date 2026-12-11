import BurnsideOdd.Tau11.LayoutChains_placement
import BurnsideOdd.Sp12YTerminal

namespace BurnsideOdd.LayoutChains
open RankCtx RankR Ind S71d GapMid RunCls Sp12C Sp12X Sp12Y
variable {m n : ℕ} {C : RankCtx (Fin m × Bool)}

def Tiles (C : RankCtx (Fin m × Bool)) (W : Wd m) (p k : ℕ) : Prop :=
  ∃ ts : List (Wd m × Bool), (ts.map Prod.fst).flatten = W ∧ ts.length ≤ k ∧
    (ts.filter Prod.snd).length ≤ p ∧
    ∀ t ∈ ts, if t.2 then PeriodSlot C t.1 else P719a.Lr t.1

theorem Tiles.append {A B : Wd m} {p q k l : ℕ} (a : Tiles C A p k) (b : Tiles C B q l) :
    Tiles C (A++B) (p+q) (k+l) := by
  obtain ⟨as,ae,ak,ap,ac⟩ := a
  obtain ⟨bs,be,bk,bp,bc⟩ := b
  refine ⟨as++bs,by simp [ae,be],by simpa using Nat.add_le_add ak bk,
    by simpa [List.filter_append] using Nat.add_le_add ap bp,?_⟩
  intro t ht
  exact (List.mem_append.mp ht).elim (ac t) (bc t)

private theorem runTiles {W : Wd m} (h : P719a.Lr W) : Tiles C W 0 1 := by
  exact ⟨[(W,false)],by simp,by simp,by simp,by simpa using h⟩

private theorem fracTiles {W : Wd m} (h : PeriodSlot C W) : Tiles C W 1 1 := by
  exact ⟨[(W,true)],by simp,by simp,by simp,by simpa using h⟩

theorem Tiles.mono {W : Wd m} {p k p' k' : ℕ} (t : Tiles C W p k) (hp : p≤p') (hk : k≤k') :
    Tiles C W p' k' := by
  obtain ⟨ts,e,l,f,ok⟩ := t
  exact ⟨ts,e,l.trans hk,f.trans hp,ok⟩

private theorem seamTiles {D F E W : Wd m} (ld : P719a.Lr D) (pf : P719a.Lr F ∨ PeriodSlot C F)
    (le : P719a.Lr E) (hit : W <:+: D++F++E) : Tiles C W 1 3 := by
  obtain ⟨df,e,rfl,hdf,he⟩ := Sp12C.infix_append_split hit
  obtain ⟨d,f,rfl,hd,hf⟩ := Sp12C.infix_append_split hdf
  have ft : Tiles C f 1 1 := by
    rcases pf with r | ⟨c,hc,fr⟩
    · exact (runTiles (P719a.lr_infix r hf)).mono (by decide) le_rfl
    · exact fracTiles ⟨c,hc,S47.frac_sub fr hf⟩
  exact ((runTiles (P719a.lr_infix ld hd)).append ft).append (runTiles (P719a.lr_infix le he))

private theorem leftTiles {F D A : Wd m} (root : ∃ c, c∈C.Root) (fp : PeriodSlot C F)
    (dr : P719a.Lr D) (short : S47.Short C 63 A) (sites : TerminalSites C A (F=[] ∧ D=[]) True) :
    Tiles C (F++D++A) 2 4 := by
  obtain ⟨P,U,S,word,hp,hu,hs,off,_⟩ := terminal_sites_spell root short sites
  by_cases lost : F=[] ∧ D=[]
  · obtain ⟨rfl,rfl⟩ := lost
    simpa [word] using (((fracTiles hp).append (runTiles hu)).append (fracTiles hs)).mono
      (by decide : 1+0+1 ≤ 2) (by decide : 1+1+1 ≤ 4)
  · rw [word,off lost,List.nil_append]
    simpa only [List.append_assoc] using
      ((((fracTiles fp).append (runTiles dr)).append (runTiles hu)).append (fracTiles hs))

private theorem rightTiles {A D F : Wd m} (root : ∃ c, c∈C.Root) (fp : PeriodSlot C F)
    (dr : P719a.Lr D) (short : S47.Short C 63 A) (sites : TerminalSites C A True (F=[] ∧ D=[])) :
    Tiles C (A++D++F) 2 4 := by
  obtain ⟨P,U,S,word,hp,hu,hs,_,off⟩ := terminal_sites_spell root short sites
  by_cases lost : F=[] ∧ D=[]
  · obtain ⟨rfl,rfl⟩ := lost
    simpa [word] using (((fracTiles hp).append (runTiles hu)).append (fracTiles hs)).mono
      (by decide : 1+0+1 ≤ 2) (by decide : 1+1+1 ≤ 4)
  · rw [word,off lost,List.append_nil]
    exact ((((fracTiles hp).append (runTiles hu)).append (runTiles dr)).append (fracTiles fp))

variable {T : TowerFull m n 11 0 (1 : ℕ∞)} {A' E B' V : Wd m} {q : ℕ}

noncomputable def leftPieces11 (g : RankPlacement11 T A' E B' V q) : ThreePieces m :=
  clipThree (seg (Cw T (T.dec 1) A' E B') (min q g.s) g.s) g.D₀
    (seg g.L g.pp g.qq) g.fromCut g.toCut

noncomputable def rightPieces11 (g : RankPlacement11 T A' E B' V q) : ThreePieces m :=
  clipThree (seg g.R (g.pp-(g.L.length+(g.d++g.f++g.e).length))
    (g.qq-(g.L.length+(g.d++g.f++g.e).length))) g.D₁
    (seg (Cw T (T.dec 1) A' E B') g.t (max (q+11*V.length) g.t))
    (g.fromCut-(g.leftText.length+g.midText.length)) (g.toCut-(g.leftText.length+g.midText.length))

def RawTerminalSites11 (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 11 1) {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm},
    Pre s.val (tieCR s.val) (s.val.dec 1) A B A' E B' V a₀ a₁ G kr mm 11 pre suf →
    ProdInst s.val (s.val.dec 1) A' E B' → (12≤mm ∨ Tight s.val V) →
    let placements := RankPlacement11 s.val A' E B' V (q0 s.val (s.val.dec 1) A' E B' pre)
    Nonempty placements → ∃ g : placements,
      TerminalSites (ctxR s.val) (leftPieces11 g).c ((leftPieces11 g).a=[] ∧ (leftPieces11 g).b=[]) True ∧
      TerminalSites (ctxR s.val) (rightPieces11 g).a True ((rightPieces11 g).c=[] ∧ (rightPieces11 g).b=[])

theorem rankTwoCover_of_sites (odd : n%2=1) (hn : 413≤n) (sites : RawTerminalSites11 m n) :
    AssemblyGeometry.RankTwoCover m n := by
  intro s w cuts
  let V := w.V
  let A' := w.left
  let E := w.side
  let B' := w.right
  let pre := w.L
  have h := w.pre
  obtain ⟨g,ls,rs⟩ := sites s h cuts.win.1.2.1 w.choice (placement odd hn w cuts)
  let q := q0 s.val (s.val.dec 1) A' E B' pre
  let C := Cw s.val (s.val.dec 1) A' E B'
  let t := q+11*V.length
  let l := leftPieces11 g
  let r := rightPieces11 g
  have ij : g.fromCut ≤ g.toCut := by unfold RankPlacement11.fromCut RankPlacement11.toCut;omega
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
  have allShort := LossStageNs.stream_short s.val hn h (GapMid.pw V 11) ⟨11,List.infix_refl _⟩
  obtain ⟨win,len⟩ := LossStageNs.pre_window s.val h
  have spell := g.spell win len
  rw [leq,req] at spell
  have liftShort {W : Wd m} (sub : W <:+: GapMid.pw V 11) : S47.Short (ctxR s.val) 58 W :=
    fun c hc z hz f => allShort c hc z (hz.trans sub) f
  have lsub : l.c <:+: GapMid.pw V 11 := by
    rw [spell]
    exact (List.suffix_append _ _).isInfix.trans ((List.prefix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix)
  have rsub : r.a <:+: GapMid.pw V 11 := by
    rw [spell]
    exact ((List.prefix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix).trans (List.suffix_append _ _).isInfix
  have HL := leftTiles root (subP leftF (seg_infix ..)) (P719a.lr_infix dl (seg_infix ..))
    ((liftShort lsub).mono (by decide : 58≤63)) ls
  have HR := rightTiles root (subP rightF (seg_infix ..)) (P719a.lr_infix dr (seg_infix ..))
    ((liftShort rsub).mono (by decide : 58≤63)) rs
  have HS := seamTiles g.leftRun g.poor g.rightRun
    (show g.seamPart <:+: g.d++g.f++g.e from (seg_infix ..).trans (seg_infix ..))
  have all := (HL.append HS).append HR
  change Tiles _ ((l.a++l.b++l.c)++g.seamPart++(r.a++r.b++r.c)) 5 11 at all
  rw [← spell] at all
  obtain ⟨ts,eq,count,period,ok⟩ := all
  exact ⟨ts,eq,by omega,period,ok⟩

end BurnsideOdd.LayoutChains
