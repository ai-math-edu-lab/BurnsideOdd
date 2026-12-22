import BurnsideOdd.Tau10.EqualityRows_ordinary

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

def rawCut {w : WindowBranches.Window s} (g : ProductCuts w) (i : ℕ) := g.raw + (i-g.pp)

theorem window_word (w : WindowBranches.Window s) :
    seg (output w) w.q (w.q+10*w.V.length) = GapMid.pw w.V 10 ∧
    w.q+10*w.V.length ≤ (output w).length := by
  have eq := P719.decomp (output w) w.left w.right
  have mid : P719.dM (output w) w.left w.right = w.L ++ GapMid.pw w.V 10 ++ w.R :=
    w.pre.2.2.2.1
  rw [mid] at eq
  have full : output w = (P719.lcp (output w) w.left ++ w.L) ++ GapMid.pw w.V 10 ++
      (w.R ++ P719.dQ (output w) w.left w.right) := by simpa only [List.append_assoc] using eq
  have size := congrArg List.length full
  have word := GapMid.seg_eq full
  change seg (output w) ((P719.lcp (output w) w.left).length + w.L.length) _ = _ ∧
    (P719.lcp (output w) w.left).length + w.L.length + 10*w.V.length ≤ _
  simp only [List.length_append, length_pw] at size word
  exact ⟨word, by omega⟩

theorem raw_coordinates {w : WindowBranches.Window s} (g : ProductCuts w) :
    g.pp ≤ g.qq ∧ g.qq ≤ g.X.length ∧ g.rawEnd ≤ (output w).length ∧
    seg (output w) g.raw g.rawEnd = seg g.X g.pp g.qq := by
  obtain ⟨start, stop, pq, bound, copy, _, _, _, _⟩ := g.win.1.2.2.2.1.2.1.1
  change g.s₃ ≤ (output w).length at stop
  have h : seg (output w) g.s₀ g.s₃ = g.sL ++ (seg g.X g.pp g.qq ++ g.sR) := by
    simpa only [List.append_assoc] using copy
  obtain ⟨_,rest⟩ := GapMid.seg_split _ _ _ start stop h
  have len := GapMid.length_seg g.X pq bound
  have size := GapMid.length_seg (output w) start stop
  rw [h] at size
  simp only [List.length_append,len] at size
  obtain ⟨raw,_⟩ := GapMid.seg_split _ _ _ (by omega) stop rest
  rw [len] at raw
  exact ⟨pq,bound,by dsimp [ProductCuts.rawEnd,ProductCuts.raw]; omega,raw⟩

theorem raw_word {w : WindowBranches.Window s} (g : ProductCuts w) {a b : ℕ}
    (lo : g.pp ≤ a) (ab : a ≤ b) (hi : b ≤ g.qq) :
    seg g.X a b = seg (output w) (rawCut g a) (rawCut g b) := by
  obtain ⟨pq,bound,stop,copy⟩ := raw_coordinates g
  have e : g.pp + (g.rawEnd - g.raw) = g.qq := by dsimp [ProductCuts.rawEnd]; omega
  have h := L718.seg_aligned stop (show g.raw ≤ g.rawEnd by dsimp [ProductCuts.rawEnd]; omega)
    (by rwa [e]) (by rwa [e]) (i:=rawCut g a) (ℓ:=b-a)
    (by dsimp [rawCut]; omega) (by dsimp [rawCut,ProductCuts.rawEnd]; omega)
  convert h.symm using 2 <;> dsimp [rawCut] <;> omega

theorem stream_facts (floor : 377 ≤ n) (tight : Tight s.val w.V) {a b : ℕ}
    (lo : g.pp ≤ a) (ab : a ≤ b) (hi : b ≤ g.qq)
    (inWin : w.q ≤ rawCut g a) (stop : rawCut g b ≤ w.q + 10*w.V.length) :
    S47.Short (ctxR s.val) 12 (seg g.X a b) ∧
      (2*w.V.length ≤ b - a → ¬ (ctxR s.val).IsFrac (seg g.X a b)) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have eq := raw_word g lo ab hi
  have win := (window_word w).1
  have sub : seg g.X a b <:+: GapMid.pw w.V 10 := by
    rw [eq, ← win]; exact seg_sub _ inWin stop
  have fv : FracPower w.V (seg g.X a b) := ⟨10, sub⟩
  refine ⟨?_, ?_⟩
  · have text : FracPower (w.V.rotate 0) (seg g.X a b) := by simpa using fv
    intro c hc z hz fz
    by_contra! large
    exact not_tight_of_frac s.val ax w.pre.2.1.1
      (fun h => w.pre.2.1.2.2.2 ((mem_root s.val).1 h)) 0 hc (S47.frac_sub text hz) fz large tight
  · rintro two ⟨r, hr, fr⟩
    have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
    have limit := S71b.frac_window_lt_two ax w.pre.2.1.1
      (fun h => w.pre.2.1.2.2.2 ((mem_root s.val).1 h)) pat.root pat.powY hr fv fr
    obtain ⟨_,qX,_,_⟩ := raw_coordinates g
    rw [GapMid.length_seg g.X ab (by omega)] at limit
    omega

def PosAt (c : Ordinary g A B) (j : ℕ) : Prop :=
  let z := start w
  let h := w.mark.length
  let stop := w.q+10*w.V.length
  g.pp < c.l ∧ c.e < g.qq ∧ w.q ≤ z j ∧ z (j+4)+h ≤ stop ∧
    (z j < rawCut g c.l ∧ rawCut g c.l < z j+h) ∧
    (z (j+1) < rawCut g c.d ∧ rawCut g c.d < z (j+1)+h) ∧
    rawCut g c.d ≤ z (j+2) ∧ z (j+2)+h ≤ rawCut g c.p ∧
    (z (j+3) < rawCut g c.p ∧ rawCut g c.p < z (j+3)+h) ∧
    (z (j+4) < rawCut g c.e ∧ rawCut g c.e < z (j+4)+h)

def Ordinary.Positioned (c : Ordinary g A B) := w.mark <:+: c.center ∧ S47.Short (ctxR s.val) 12 c.center

theorem Ordinary.center_mark (c : Ordinary g A B) (pos : c.Positioned) : w.mark <:+: c.center := pos.1

noncomputable abbrev Ordinary.reflectedRoot (c : Ordinary g A B) := inverseWord s (c.b.rotate c.u.length)

namespace Ordinary

variable (c : Ordinary g A B)

theorem recut_lengths :
    c.l ≤ c.d ∧ c.d ≤ c.p ∧ c.p ≤ c.e ∧
    c.e + (P719.dQ c.E₃ c.E₁ c.E₂).length = g.left.length+g.middle.length := by
  have sizes := congrArg List.length c.split
  obtain ⟨_,_,_,_,_,_,_,word,_⟩ := c.selected
  have orig := congrArg List.length word
  simp only [List.length_append] at sizes orig
  simp only [l,d,p,e,armL,center,List.length_append] at *
  omega

end Ordinary

theorem Ordinary.seam_lengths (c : Ordinary g A B) (floor : 377 ≤ n) (_tight : Tight s.val w.V) (pos : c.Positioned) :
    c.v.length < 32*c.b.length ∧ c.Q.length < 40*c.b.length ∧
    11*c.b.length ≤ c.x.length ∧ 11*c.b.length ≤ c.y.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hb,fu,_,spell,Qshort,_,lx,ly,_⟩ := c.selected
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  let inv := winv (ctxR s.val).inv
  have root := ax.root_inv _ hb
  have neg := c.below_complement
  have fv : FracPower (inv c.b) c.v := ⟨n,(show c.v <+: _ from ⟨_,neg.append_winv⟩).isInfix⟩
  have sd := S47.side_short ax c.two.side_D₂
  have se := S47.side_short ax c.two.side_E₁
  have fd : c.D₂ <:+: c.v := by
    rw [c.two.hv]
    exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix
  have fe : c.E₁ <:+: c.v := by rw [c.two.hv]; exact (List.suffix_append _ _).isInfix
  have ld := sd _ root _ (List.infix_refl _) (S47.frac_sub fv fd)
  have le := se _ root _ (List.infix_refl _) (S47.frac_sub fv fe)
  have short := pos.2
  have lc := short _ root _ (List.infix_refl _) (S47.frac_sub fv c.center_bare)
  have lv := congrArg List.length c.two.hv
  simp only [List.length_append] at lv
  change c.D₂.length < 10*(winv _ c.b).length at ld
  change c.E₁.length < 10*(winv _ c.b).length at le
  simp only [winv_length] at ld le lc
  have lc' : c.P₀.length ≤ c.center.length := by simp only [center,List.length_append]; omega
  have vb : c.v.length < 32*c.b.length := by omega
  have fq : FracPower c.b c.Q := S47.frac_sub fu ⟨c.x,c.y,spell.symm⟩
  have sq : c.Q.length < 40*c.b.length := Qshort _ hb _ (List.infix_refl _) fq
  have eq := neg.length
  change c.u.length + c.v.length = n*c.b.length at eq
  have su := congrArg List.length spell
  simp only [List.length_append] at su
  have ends : (n-72)*c.b.length < c.x.length+c.y.length := by
    have := Nat.mul_le_mul_right c.b.length (show 72 ≤ n by omega)
    rw [Nat.sub_mul]; omega
  have en : ((n:ℚ)-72)*c.b.length < (c.x.length:ℚ)+c.y.length := by
    have h : (72:ℕ) ≤ n := by omega
    exact_mod_cast (show (n-72)*c.b.length < c.x.length+c.y.length from ends)
  have floor' := Nat.mul_le_mul_right c.b.length floor
  have fl : (377:ℚ)*c.b.length ≤ (n:ℚ)*c.b.length := by exact_mod_cast floor'
  change (c.x.length:ℚ) ≤ ((n:ℚ)/2+3*10+1)*c.b.length at lx
  change (c.y.length:ℚ) ≤ ((n:ℚ)/2+3*10+1)*c.b.length at ly
  refine ⟨vb,sq,?_,?_⟩
  · exact_mod_cast (show (11:ℚ)*c.b.length ≤ c.x.length by nlinarith)
  · exact_mod_cast (show (11:ℚ)*c.b.length ≤ c.y.length by nlinarith)

theorem Ordinary.both_factor_turns (c : Ordinary g A B) (odd : n%2=1) (floor : 377 ≤ n)
    (tight : Tight s.val w.V) (pos : c.Positioned) :
    Nonempty (FactorTurn s A c.P c.x c.b) ∧
    Nonempty (FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot) := by
  obtain ⟨_,_,leftSeed,rightSeed⟩ := c.seam_lengths floor tight pos
  obtain ⟨canA,canB,_,_,_,pre,suf,_,_,left,right,_,_,root,_,maximal,spell,_⟩ := c.selected
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have comp := c.below_complement
  have invComp : (ctxR s.val).IsCompl c.reflectedRoot (inverseWord s c.u) (inverseWord s c.v) := by
    obtain ⟨_,_,ray⟩ := comp.rotate_pow (ax.root_primitive _ root).length_pos
    exact ⟨c.v,ray,rfl⟩
  have rootR := ax.root_inv _ (ax.root_rotate _ root c.u.length)
  have maxR := ax.maxOcc_winv maximal
  have lpre : c.P++c.x <+: A := (left ▸ List.prefix_append _ _ : c.P++c.x <+: w.left).trans pre
  have rsuf : c.y++c.S <:+ B := (by rw [right,List.append_assoc]; exact List.suffix_append _ _ :
    c.y++c.S <:+ w.right) |>.trans suf
  obtain ⟨tail,eqR⟩ := rsuf
  have rpre : inverseWord s c.S ++ inverseWord s c.y <+: inverseWord s B := by
    exact ⟨inverseWord s tail,by simpa only [inverseWord,winv_append] using congrArg (inverseWord s) eqR⟩
  have ilen : c.reflectedRoot.length = c.b.length := by simp [Ordinary.reflectedRoot,inverseWord,winv_length]
  have rSpell : inverseWord s c.u = inverseWord s c.y ++ (inverseWord s c.Q ++ inverseWord s c.x) := by
    rw [spell]; simp only [inverseWord,winv_append,List.append_assoc]
  rw [rSpell] at invComp
  change (ctxR s.val).MaxOcc (inverseWord s c.S) (inverseWord s c.u) (inverseWord s c.P) at maxR
  rw [rSpell] at maxR
  have lSpell : c.u = c.x ++ (c.Q ++ c.y) := by simpa only [List.append_assoc] using spell
  rw [lSpell] at maximal comp
  exact ⟨factor_turn_exists odd floor canA maximal root comp leftSeed lpre,
    factor_turn_exists odd floor (ordinary_inverse_can odd floor canB) maxR rootR invComp
      (by simpa only [ilen,inverseWord,winv_length] using rightSeed) rpre⟩

end BurnsideOdd.TenRows.EqualityRows
