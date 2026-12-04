import BurnsideOdd.Sp12YAgreement
import BurnsideOdd.Sp12YProtection

namespace BurnsideOdd.Sp12Y
open RankCtx RankR S71 S71b S71c GapMid Sp12X

variable {α : Type*}

theorem arc_add (w : List α) (hp) (r l t : ℕ) :
    arc w hp r (l+t) = arc w hp r l ++ arc w hp (r+l) t := by
  apply List.ext_getElem?
  intro i
  by_cases h : i<l
  · rw [List.getElem?_append_left (by simpa using h),arc_letter hp h,arc_letter hp (by omega : i<l+t)]
  · rw [List.getElem?_append_right (by simp;omega),arc_length]
    by_cases hi : i<l+t
    · rw [arc_letter hp hi,arc_letter hp (by omega : i-l<t),show r+l+(i-l)=r+i by omega]
    · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by simp;omega)]

private theorem arc_eq {V a : List α} (vp ap) {r t l : ℕ}
    (eq : Agrees V a r t l) : arc V vp r l = arc a ap t l := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j<l
  · rw [arc_letter vp hj,arc_letter ap hj]; exact eq j hj
  · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by simp;omega)]

variable {m n k : ℕ} {T : TowerFull m n 12 0 (k : ℕ∞)} {V a : Wd m}

private theorem arc_nonperiod (ax : (ctxR T).Axioms) (ha : a∈(ctxR T).Root) (vp)
    {r l i j : ℕ} (room : i+13*a.length ≤ l)
    (shared : FracPower a (arc V vp (r+i) (13*a.length)))
    (index : j+a.length < l)
    (bad : BurnsideOdd.pw V (r+j) ≠ BurnsideOdd.pw V (r+(j+a.length))) :
    ∀ c∈(ctxR T).Root, ¬FracPower c (arc V vp r l) := by
  intro c hc fc
  have sub := arc_sub V vp (r:=r) room
  have eq := ax.root_length_eq ha hc shared (S47.frac_sub fc sub) (by rw [arc_length];exact le_rfl)
  have p := fc.period j (by rw [arc_length,eq];exact index)
  rw [eq,arc_letter vp (by omega : j<l),arc_letter vp index] at p
  exact bad p

theorem agreement_tile (hn : 449≤n) (vp : 0<V.length) (ha : a∈(ctxR T).Root)
    (h : Agreement V a) :
    let i := h.r+13*a.length
    Passes (ctxR T) (V.rotate i) ∧
    ∃ (L I R c : Wd m) (x y : Fin m × Bool),
      c∈(ctxR T).Root ∧ GapMid.pw (V.rotate i) 2=L++[x]++I++[y]++R ∧
      [x]++I++[y]=GapMid.pw c 12 ++ GapMid.pw c 12 ∧
      (∀ b∈(ctxR T).Root, ¬FracPower b (L++[x])) ∧
      (∀ b∈(ctxR T).Root, ¬FracPower b ([y]++R)) := by
  let d := a.length
  let v := V.length
  let p := 13*d
  let i := h.r+p
  let z := max v h.B
  let u := z-p
  let tail := 2*v-u-24*d
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have ap := (ax.root_primitive a ha).length_pos
  have lo : 26*d ≤ h.B := h.length_lo
  have hi : h.B<v+d := h.length_hi
  have dp : 0<d := ap
  have iz : p+u=z := by dsimp [p,u,z];omega
  have zlo : v ≤ z := le_max_left ..
  have blo : h.B ≤ z := le_max_right ..
  have zhi : z < v+d := by dsimp [z];omega
  have endz : z+24*d ≤ 2*v := by omega
  have within : z-v+24*d ≤ h.B := by dsimp [z];omega
  have total : u+24*d+tail=2*v := by dsimp [tail];omega
  have eqAt {j l : ℕ} (b : j+l≤h.B) :
      arc V vp (h.r+j) l=arc a ap (h.t+j) l := by
    apply arc_eq
    intro t ht
    simpa only [Nat.add_assoc] using h.same (j+t) (by omega)
  have near {l : ℕ} (en : h.B < p+l) :
      ∀ c∈(ctxR T).Root, ¬FracPower c (arc V vp i l) := by
    apply arc_nonperiod ax ha vp (i:=0) (j:=h.B-p-d) (by dsimp [p] at *;omega)
    · rw [Nat.add_zero,show i=h.r+p from rfl,eqAt (by dsimp [p];omega : p+13*a.length≤h.B)]
      exact arc_frac ..
    · change h.B-p-d+d<l; dsimp [p] at *;omega
    · have e : p+(h.B-p-d)=h.B-d := by dsimp [p] at *;omega
      have f : h.B-d+d=h.B := by omega
      change BurnsideOdd.pw V (h.r+p+(h.B-p-d)) ≠ BurnsideOdd.pw V (h.r+p+(h.B-p-d+d))
      rw [Nat.add_assoc,e,show h.r+p+(h.B-p-d+d)=h.r+h.B by omega,h.same _ (by omega : h.B-d<h.B)]
      intro same
      apply h.right
      rw [← same,show h.t+h.B=(h.t+(h.B-d))+a.length by change h.t+h.B=h.t+(h.B-d)+d;omega,pw_add_length]
  have far {j l : ℕ} (start : j < 2*v) (endpt : 2*v+p ≤ j+l) :
      ∀ c∈(ctxR T).Root, ¬FracPower c (arc V vp (h.r+j) l) := by
    have shift (s : ℕ) : BurnsideOdd.pw V (s+2*v)=BurnsideOdd.pw V s := by
      rw [show s+2*v=s+V.length+V.length by dsimp [v];omega,pw_add_length,pw_add_length]
    have rp := h.rpos
    have tp := h.tpos
    apply arc_nonperiod ax ha vp (i:=2*v-j) (j:=2*v-1-j) (by change 2*v-j+p≤l;omega)
    · apply fracPower_of_letters ap (ρ:=h.t)
      intro t ht
      rw [arc_length] at ht
      rw [arc_letter vp ht,show h.r+j+(2*v-j)+t=(h.r+t)+2*v by omega,shift]
      exact h.same t (by change t<13*d at ht;omega)
    · change 2*v-1-j+d<l;dsimp [p] at endpt;omega
    · rw [show h.r+j+(2*v-1-j)=h.r-1+2*v by omega,shift,
        show h.r+j+(2*v-1-j+a.length)=(h.r+(d-1))+2*v by change h.r+j+(2*v-1-j+d)=(h.r+(d-1))+2*v;omega,shift,
        h.same _ (by omega : d-1<h.B)]
      rw [show h.t+(d-1)=(h.t-1)+a.length by change h.t+(d-1)=h.t-1+d;omega,pw_add_length]
      exact h.left
  have onetile : arc V vp i v = V.rotate i := by simpa [GapMid.pw,v] using arc_power V vp i 1
  have pass : Passes (ctxR T) (V.rotate i) := by
    rw [← onetile]
    refine ⟨⟨a.rotate (h.t+p),ax.root_rotate _ ha _,?_⟩,near (by dsimp [p];omega)⟩
    have sub := arc_sub V vp (r:=i) (i:=0) (t:=12*d) (l:=v) (by omega)
    rw [Nat.add_zero,show i=h.r+p from rfl,eqAt (by dsimp [p];omega : p+12*d≤h.B),arc_power] at sub
    exact sub
  let c := a.rotate (h.t+(z-v))
  have middle : arc V vp (i+u) (24*d)=GapMid.pw c 12++GapMid.pw c 12 := by
    rw [← GapMid.pw_add,← arc_power a ap]
    apply arc_eq
    intro t ht
    change t<24*d at ht
    change BurnsideOdd.pw V (h.r+p+u+t)=BurnsideOdd.pw a (h.t+(z-v)+t)
    rw [show h.r+p+u+t=(h.r+((z-v)+t))+V.length by change h.r+p+u+t=h.r+((z-v)+t)+v;omega,pw_add_length,Nat.add_assoc]
    exact h.same _ (by omega)
  let L := arc V vp i u
  let I := arc V vp (i+u+1) (24*d-2)
  let R := arc V vp (i+u+24*d) tail
  obtain ⟨x,ex⟩ : ∃ x, arc V vp (i+u) 1=[x] := List.length_eq_one_iff.mp (arc_length ..)
  obtain ⟨y,ey⟩ : ∃ y, arc V vp (i+u+24*d-1) 1=[y] := List.length_eq_one_iff.mp (arc_length ..)
  have mi : arc V vp (i+u) (24*d)=[x]++I++[y] := by
    rw [show 24*d=1+(24*d-2+1) by omega,arc_add,ex,arc_add,show i+u+1+(24*d-2)=i+u+24*d-1 by omega,ey,List.append_assoc]
  have word : GapMid.pw (V.rotate i) 2=L++[x]++I++[y]++R := by
    rw [← arc_power V vp,← total,arc_add,arc_add,mi]
    simp only [L,R,List.append_assoc,Nat.add_assoc]
  refine ⟨pass,L,I,R,c,x,y,ax.root_rotate _ ha _,word,mi.symm.trans middle,?_,?_⟩
  · have e := near (l:=u+1) (by omega)
    rwa [arc_add,ex] at e
  · have e := far (j:=p+u+24*d-1) (l:=1+tail) (by omega) (by omega)
    rw [show h.r+(p+u+24*d-1)=i+u+24*d-1 by dsimp [i];omega,arc_add,ey,
      show i+u+24*d-1+1=i+u+24*d by omega] at e
    exact e
end BurnsideOdd.Sp12Y
