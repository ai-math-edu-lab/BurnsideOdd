import BurnsideOdd.Tau10.SlackRows_twoclip
import BurnsideOdd.Tau10.RowConstruction_pfactor

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR Ind GapMid S71d RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem blocked_price {F L P x t u S a loss : Wd m} (floor : 377≤n)
    (word : F=P++x++t) (mx : (ctxR s.val).MaxOcc P u S) (root : a∈(ctxR s.val).Root)
    (frac : FracPower a u) (part : x <+: u) (big : 11*a.length≤x.length)
    (near : P=L++loss) (cost : S47.Short (ctxR s.val) 10 loss) :
    ¬RowConstruction.Reader (ctxR s.val) F L := by
  rintro ⟨c,hc,i,e,lt,le,fr,high,band⟩
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pl := congrArg List.length near
  simp only [List.length_append] at pl
  have q := RowConstruction.stop10 ax rfl word part mx root frac big hc (by omega) fr
  have len := congrArg List.length word
  simp only [List.length_append] at len
  have l := RowConstruction.piece ax hc fr rfl band le_rfl (by omega : L.length≤F.length)
  have sp : F=L++loss++(x++t) := by rw [word,near]; simp only [List.append_assoc]
  have lossWord := GapMid.seg_eq sp
  rw [←pl] at lossWord
  have h := RowConstruction.piece ax hc fr lossWord cost lt.le (by omega)
  omega

theorem blocked_ends {b : Layout w} {g : ProductCuts w} {o : Operands w}
    (floor : 377≤n) (h : PrepInput g o) (same : b.ops=o) {l r : Wd m}
    (left : h.P=b.p.near++l) (right : h.S=r++b.p.far)
    (ls : S47.Short (ctxR s.val) 10 l) (rs : S47.Short (ctxR s.val) 10 r)
    (hx : 11*h.a.length≤h.x.length) (hy : 11*h.a.length≤h.y.length) :
    ∀ side, ¬RowConstruction.Reader (ctxR s.val) (b.operand side) (RowConstruction.armPrefix b side) := by
  obtain ⟨_,_,_,_,_,pre,suf,_,_,lw,rwrd,_,_,root,frac,mx,spell,_⟩ := h.seam
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  intro side
  cases side
  · obtain ⟨tail,eq⟩ := pre
    apply blocked_price floor (x:=h.x) (t:=h.t++tail) _ mx root frac _ hx left ls
    · change b.ops.A=_;rw [same,←eq,lw];simp only [List.append_assoc]
    · exact ⟨_,by simpa only [List.append_assoc] using spell.symm⟩
  · let inv := winv (ctxR s.val).inv
    obtain ⟨tail,eq⟩ := suf
    apply blocked_price floor (x:=inv h.y) (t:=inv h.z++inv tail)
      (loss:=inv r) _ (ax.maxOcc_winv mx) (ax.root_inv _ root) (fracPower_winv _ frac)
      _ _ _ (LayLarge.short_winv s.val ax rs)
    · simp only [inv,Layout.operand,ite_true,same,ctxR_winv,←eq,rwrd,FreeGroup.invRev_append,List.append_assoc]
    · exact ⟨inv h.core++inv h.x,by simp only [inv,spell,winv_append,List.append_assoc]⟩
    · simpa only [inv,winv_length] using hy
    · simp only [right,inv,RowConstruction.armPrefix,ite_true,ctxR_winv,FreeGroup.invRev_append]

theorem two_clip_caps (b : Layout w) (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V)
    (old : RowConstruction.Original b) (both : ∀ d, b.clipped d) (t : Trims b)
    (blocked : ∀ d, ¬RowConstruction.Reader (ctxR s.val) (b.operand d) (RowConstruction.armPrefix b d)) :
    ∀ d, net t d≤2 ∧ (2≤net t d → t.inner d=0) := by
  intro d
  obtain ⟨four,small⟩ := RowConstruction.clipped_caps b odd floor tight old d (both d) t
  have one := RowConstruction.terminal_one b floor t (RowConstruction.terminal_read b floor t) d
  rw [RowConstruction.terminal_card] at one
  have physical := RowConstruction.net_add_debit b t d
  have off (two : 2≤net t d) : t.inner d=0 := by
    by_contra nz
    exact blocked d (clipped_reader b floor tight both d (by omega) (by omega)
      ((t.maxInner d (both d)).1.resolve_left nz))
  exact ⟨by by_contra! big; exact big.not_ge (small (off big.le)),off⟩

theorem selected_blocked (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (floor : 377≤n) :
    ∀ d, ¬RowConstruction.Reader (ctxR s.val) (r.a.operand d) (RowConstruction.armPrefix r.a d) := by
  have src := r.source
  rw [(parameters r key).1] at src
  exact RowConstruction.p_factors floor src.2.2.2 ((interior_short r key floor).infix
    ⟨r.a.p.side₁,r.a.p.side₂++r.a.p.forward,by simp only [interior,List.append_assoc]⟩)

open private seeds from BurnsideOdd.Tau10.SlackRows_turns in
theorem no_literal_two_clips (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (both : ∀ d, r.a.clipped d)
    (h : PrepInput r.a.cuts r.a.ops) (fw : Forward r h) (lit : r.a.cuts.X=h.P++h.v++h.S) : False := by
  obtain ⟨b,bc,bo,_,sp,cl,⟨t⟩,recount⟩ := literal_recount r key floor h fw lit
  obtain ⟨pre,d,e,ρ,d₂,d₃,v₀,Y,e₁,e₂,K,tail,orig,_,mid,_,_,_,dep,_,_⟩ := fw
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have root := h.seam.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have pos := (ax.root_primitive _ root).length_pos
  obtain ⟨x,y⟩ := seeds h floor (by omega)
  have blocked := blocked_ends (b:=b) floor h bo (l:=[]) (r:=[]) (by simp [sp]) (by simp [sp])
    (S47.short_nil ax (by decide)) (S47.short_nil ax (by decide)) (by omega) (by omega)
  have old : RowConstruction.Original b := by
    left;rw [bc]
    obtain ⟨a,c,l,g⟩ := interior_visible r key
    simp only [orig,interior,List.append_nil,List.nil_append,List.length_append] at a c l g
    unfold twoOriginal visible project ProductCuts.rawEnd
    simp only [mid,List.length_append]
    omega
  have cap := two_clip_caps b odd floor r.hypotheses.1 old (fun d => (cl d).mpr (both d)) t blocked
  have ec := congrArg (fun u : Tuple => u.2.1) r.counts
  change r.b.clips=bit (r.a.clipped false)+bit (r.a.clipped true) at ec
  simp only [both,bit,ite_true] at ec
  have := (cap false).1;have := (cap true).1;have := recount t;omega

end BurnsideOdd.TenRows.SlackRows
