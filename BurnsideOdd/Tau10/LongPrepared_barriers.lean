import BurnsideOdd.Tau10.LongPrepared_agreement

namespace BurnsideOdd.LongPrepared

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls

open Sp12Y (arc arc_length arc_add arc_power arc_frac arc_letter)

variable {α : Type*} {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem arc_laps (V : List α) (vp) (r j l : ℕ) :
    arc V vp (r+j*V.length) l = arc V vp r l := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<l
  · rw [arc_letter vp hi,arc_letter vp hi,Nat.add_right_comm,S71.pw_add_mul]
  · simp only [List.getElem?_eq_none (by simp; omega : (arc V vp (r+j*V.length) l).length ≤ i),
      List.getElem?_eq_none (by simp; omega : (arc V vp r l).length ≤ i)]

theorem Unreadable.extend {C : RankCtx α} {x y : List α} (h : Unreadable C x) (sub : x <:+: y) :
    Unreadable C y := fun c hc f => h c hc (S47.frac_sub f sub)

def Protected (Y : Wd m) : Prop :=
  ∃ (L I R c : Wd m) (x y : Fin m × Bool),
    c∈(ctxR T).Root ∧ Y=L++[x]++I++[y]++R ∧
    [x]++I++[y]=GapMid.pw c 10 ++ GapMid.pw c 10 ∧
    (∀ b∈(ctxR T).Root, ¬FracPower b (L++[x])) ∧
    (∀ b∈(ctxR T).Root, ¬FracPower b ([y]++R)) ∧ S47.Short (ctxR T) 53 (Y)

theorem block_inv (ax : (ctxR T).Axioms) {Y : Wd m} (block : Protected T Y) :
    Protected T (winv (ctxR T).inv Y) := by
  let inv := (ctxR T).inv
  obtain ⟨L,I,R,c,x,y,hc,w,p,l,r,sh⟩ := block
  have sing (t : Fin m × Bool) : winv inv [t]=[inv t] := rfl
  have rev {W : Wd m} (no : ∀ b∈(ctxR T).Root, ¬FracPower b W) :
      ∀ b∈(ctxR T).Root, ¬FracPower b (winv inv W) := by
    intro b hb f
    have back := fracPower_winv inv f
    rw [winv_winv ax.inv_inv] at back
    exact no _ (ax.root_inv _ hb) back
  refine ⟨winv inv R,winv inv I,winv inv L,winv inv c,inv y,inv x,ax.root_inv _ hc,?_,?_,?_,?_,?_⟩
  · simpa only [GapMid.pw,winv_pow,winv_append,sing,List.append_assoc] using congrArg (winv inv) w
  · simpa only [GapMid.pw,winv_pow,winv_append,sing,List.append_assoc] using congrArg (winv inv) p
  · simpa only [winv_append,sing] using rev r
  · simpa only [winv_append,sing] using rev l
  · simpa only [GapMid.pw,winv_pow] using LayLarge.short_winv T ax sh

theorem common_prefix_pair {X A Y L P u S : Wd m} {cut : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n)
    (block : Protected T Y)
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-115)) (can : A∈(rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) X P u S) (lx : L <+: X) (la : L <+: A)
    (before : P.length≤cut) (bound : cut≤L.length) : ¬Y <:+: L.drop cut := by
  rintro ⟨p,t,eq⟩
  obtain ⟨D,I,F,c,x,y,hc,w,pow,near,far,sh⟩ := block
  let G := L.take cut++p
  let Q := D++[x]++I++[y]++F
  change Y=Q at w
  have l : L=G++Q++t := by
    conv_lhs => rw [← List.take_append_drop cut L,←eq,w]
    simp only [G,List.append_assoc]
  obtain ⟨r,ex⟩ := lx
  obtain ⟨r',ea⟩ := la
  have word (K : Wd m) : L++K=G++Q++(t++K) := by
    conv_lhs => rw [l]
    simp only [List.append_assoc]
  rw [←ex,word] at scan turn
  rw [←ea,word] at can
  apply WindowPassing.long_pair_guard T spec odd hn hc pow (by change S47.Short _ 53 Q; rwa [←w]) near far scan can turn
  simp only [G,List.length_append,List.length_take,Nat.min_eq_left bound]
  omega

theorem Protected.unreadable {Y : Wd m} (blk : Protected T Y) : Unreadable (ctxR T) Y := by
  obtain ⟨L,I,R,c,x,y,_,rfl,_,left,_,_⟩ := blk
  apply Unreadable.extend left
  exact ⟨[],I++[y]++R,by simp [List.append_assoc]⟩

theorem protected_arc {V a : Wd m} (vp : 0<V.length) (h : Agreement V a)
    (ax : (ctxR T).Axioms) (ha : a∈(ctxR T).Root)
    (sh : ∀ W, FracPower V W → S47.Short (ctxR T) 53 W) :
    Protected T (arc V vp (h.r+h.B-11*a.length) (2*V.length+11*a.length-(h.B-11*a.length))) := by
  let d := a.length
  let v := V.length
  let p := h.B-11*d
  let z := max v h.B
  let i := h.r+p
  let u := z-p
  let tail := 2*v+11*d-(z+20*d)
  have dp : 0<d := (ax.root_primitive a ha).length_pos
  have lo : 32*d≤h.B := h.length_lo
  have hi : h.B<v+d := h.length_hi
  have rp := h.rpos
  have pp : p+11*d=h.B := by dsimp [p];omega
  have zv : v≤z := le_max_left ..
  have zb : h.B≤z := le_max_right ..
  have zhi : z<v+d := by dsimp [z];omega
  have zu : p+u=z := by dsimp [u];omega
  have ends : z+20*d≤2*v := by omega
  have total : u+20*d+tail=2*v+11*d-p := by dsimp [tail];omega
  let c := a.rotate (h.t+(z-v))
  have middle : arc V vp (i+u) (20*d)=GapMid.pw c 10 ++ GapMid.pw c 10 := by
    rw [← GapMid.pw_add,show i+u=(h.r+(z-v))+1*V.length by change h.r+p+u=_+1*v;omega,arc_laps]
    exact agreement_power h vp dp (z-v) 20 (by change z-v+20*d≤h.B;omega)
  let L := arc V vp i u
  let I := arc V vp (i+u+1) (20*d-2)
  let R := arc V vp (i+u+20*d) tail
  obtain ⟨x,ex⟩ : ∃ x, arc V vp (i+u) 1=[x] := List.length_eq_one_iff.mp (arc_length ..)
  obtain ⟨y,ey⟩ : ∃ y, arc V vp (i+u+20*d-1) 1=[y] := List.length_eq_one_iff.mp (arc_length ..)
  have mi : arc V vp (i+u) (20*d)=[x]++I++[y] := by
    rw [show 20*d=1+(20*d-2+1) by omega,arc_add,ex,arc_add,show i+u+1+(20*d-2)=i+u+20*d-1 by omega,ey,List.append_assoc]
  have word : arc V vp i (2*v+11*d-p)=L++[x]++I++[y]++R := by
    rw [←total,arc_add,arc_add,mi]
    simp only [L,R,List.append_assoc,Nat.add_assoc]
  have start : h.r+h.B-11*a.length=i := by change h.r+h.B-11*d=h.r+p;omega
  rw [start]
  refine ⟨L,I,R,c,x,y,ax.root_rotate _ ha _,word,mi.symm.trans middle,?_,?_,sh _ (arc_frac ..)⟩
  · have first := right_block ax ha vp h
    rw [start] at first
    have ext := first.extend (arc_inside V vp (s:=i) (e:=u+1) le_rfl (by change i+(11*d+1) ≤ i+(u+1);omega))
    rwa [arc_add,ex] at ext
  · have last := left_block ax ha vp h
    rw [← arc_laps V vp (h.r-1) 2] at last
    have ext := last.extend (arc_inside V vp (s:=i+u+20*d-1) (e:=1+tail)
      (by change h.r+p+u+20*d-1 ≤ h.r-1+2*v;omega)
      (by change h.r-1+2*v+(1+11*d) ≤ h.r+p+u+20*d-1+(1+tail);omega))
    rw [arc_add,ey,show i+u+20*d-1+1=i+u+20*d by omega] at ext
    exact ext

end BurnsideOdd.LongPrepared
