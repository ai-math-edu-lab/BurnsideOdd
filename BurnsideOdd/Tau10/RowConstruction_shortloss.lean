import BurnsideOdd.Tau10.RowConstruction_jointfour
import BurnsideOdd.Tau10.RowConstruction_hidden

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} {a : Layout w}

theorem ordinary_visible (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (alive : ∀ r, (a.arm r).lo < (a.arm r).hi) :
    S47.Short (ctxR s.val) 12 a.p.ordinary := by
  let middle := a.p.side₁++a.p.ordinary++a.p.side₂++a.p.forward
  have spell : a.cuts.X=a.p.near++middle++a.p.far := by
    simpa [Spelling.words,middle,List.append_assoc] using a.spell
  have sz := congrArg List.length spell
  simp only [List.length_append] at sz
  have b1 : a.bd 1=project a.cuts a.p.near.length := by simp [Layout.bd,Spelling.words]
  have b5 : a.bd 5=project a.cuts (a.p.near.length+middle.length) := by
    simp [Layout.bd,Spelling.words,middle,List.length_append,Nat.add_assoc]
  obtain ⟨b0,b6⟩ := bd_ends a
  have left := alive false; have right := alive true
  change visible w (a.bd 0)<visible w (a.bd 1) at left
  change visible w (a.bd 5)<visible w (a.bd 6) at right
  rw [b0] at left; rw [b6] at right
  unfold visible at left right
  have ord := bd_mono a (show 1≤5 by decide)
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have endp : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  have sh := visible_short (w:=w) floor tight (x:=a.bd 1) (y:=a.bd 5) (by omega) (by omega)
  rw [raw_read a (by omega) ord (by omega)] at sh
  unfold project at b1 b5
  rw [show a.cuts.pp+(a.bd 1-a.cuts.raw)=a.p.near.length by omega,
      show a.cuts.pp+(a.bd 5-a.cuts.raw)=a.p.near.length+middle.length by omega,GapMid.seg_eq spell] at sh
  exact sh.infix ⟨a.p.side₁,a.p.side₂++a.p.forward,by simp [middle,List.append_assoc]⟩

private theorem no_short_reader {α : Type*} {C : RankCtx α} (ax : C.Axioms) (tau : C.τ=10)
    {A L D x rest w S a : List α} (eq : A=(L++D)++x++rest)
    (short : S47.Short C 20 D) (xp : x <+: w) (maxW : C.MaxOcc (L++D) w S)
    (ha : a ∈ C.Root) (fw : FracPower a w) (len : 11*a.length≤x.length) :
    ¬Reader C A L := by
  rintro ⟨c,hc,b,z,before,endp,fr,big,stream⟩
  have plen : (L++D).length=L.length+D.length := List.length_append
  have bound := stop10 ax tau eq xp maxW ha fw len hc (by omega : b<(L++D).length) fr
  have ar : A=L++D++(x++rest) := by simpa only [List.append_assoc] using eq
  have alen := congrArg List.length ar
  simp only [List.length_append] at alen
  have near := piece ax hc fr rfl stream le_rfl (by omega)
  have loss := piece ax hc fr (GapMid.seg_eq ar) short before.le (by omega)
  omega

theorem short_left (floor : 377≤n) (h : PrepInput a.cuts a.ops) {D : Wd m}
    (lp : h.P=a.p.near++D) (short : S47.Short (ctxR s.val) 20 D) (len : 11*h.a.length≤h.x.length) :
    ¬Reader (ctxR s.val) a.ops.A a.p.near := by
  obtain ⟨_,_,_,_,_,⟨rest,ae⟩,_,_,_,left,_,_,_,ha,fr,hm,eq,_⟩ := h.seam
  have A : a.ops.A=(a.p.near++D)++h.x++(h.t++rest) := by rw [← ae,left,lp]; simp only [List.append_assoc]
  rw [lp] at hm
  exact no_short_reader (hyps s.val (by omega) (by decide) (by omega)).1 rfl A short
    ⟨h.core++h.y,by simp only [eq,List.append_assoc]⟩ hm ha fr len

theorem short_right (floor : 377≤n) (h : PrepInput a.cuts a.ops) {D : Wd m}
    (lp : h.S=D++a.p.far) (short : S47.Short (ctxR s.val) 20 D) (len : 11*h.a.length≤h.y.length) :
    ¬Reader (ctxR s.val) (FreeGroup.invRev a.ops.B) (FreeGroup.invRev a.p.far) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨_,_,_,_,_,_,⟨rest,be⟩,_,_,_,right,_,_,ha,fr,hm,eq,_⟩ := h.seam
  let inv := (ctxR s.val).inv
  have B : winv inv a.ops.B=(winv inv a.p.far++winv inv D)++winv inv h.y++(winv inv h.z++winv inv rest) := by
    rw [←be,right,lp]; simp only [winv_append,List.append_assoc]
  have maxW := ax.maxOcc_winv hm
  rw [lp,winv_append] at maxW
  have xp : winv inv h.y <+: winv inv h.u := by rw [eq,winv_append]; exact List.prefix_append _ _
  have lens : 11*(winv inv h.a).length≤(winv inv h.y).length := by rwa [winv_length,winv_length]
  simpa only [inv,ctxR_winv] using no_short_reader ax rfl B (LayLarge.short_winv s.val ax short) xp maxW (ax.root_inv _ ha) (fracPower_winv inv fr) lens

end BurnsideOdd.TenRows.RowConstruction
