import BurnsideOdd.Tau11.LayoutAnchors_rows
import BurnsideOdd.Sp12YLong

namespace BurnsideOdd.LayoutAnchors
open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls
open AssemblyGeometry
open Sp12X (seg_concat CellCap)
open Sp12Y (arc arc_length arc_letter arc_add arc_power arc_frac arc_sub Agrees)
variable {α : Type*}
def Short35 (C : RankCtx α) (V : List α) : Prop := ∀ W, FracPower V W → S47.Short C 35 W

structure Agreement (V a : List α) where
  r : ℕ
  t : ℕ
  B : ℕ
  rpos : 0 < r
  tpos : 0 < t
  length_lo : 35*a.length ≤ B
  length_hi : B < V.length+a.length
  same : Agrees V a r t B
  left : BurnsideOdd.pw V (r-1) ≠ BurnsideOdd.pw a (t-1)
  right : BurnsideOdd.pw V (r+B) ≠ BurnsideOdd.pw a (t+B)

theorem maximal_agreement {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n)
    {V : Wd m} (nr : NonRoot T V) (failure : ¬ Short35 (ctxR T) V) :
    ∃ a ∈ (ctxR T).Root, Nonempty (Agreement V a) := by
  classical
  unfold Short35 S47.Short at failure
  push Not at failure
  obtain ⟨W,fW,a,ha,z,hz,fz,big⟩ := failure
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have vp := nr.1.length_pos
  have ap := (ax.root_primitive a ha).length_pos
  let P := fun B => ∃ r t, Agrees V a r t B
  have bound {B} (h : P B) : B < V.length+a.length := by
    obtain ⟨r,t,same⟩ := h
    let u := arc V vp r B
    have fu : FracPower a u := fracPower_of_letters ap fun j hj => by
      change j < (arc V vp r B).length at hj
      simp only [arc_length] at hj
      exact (arc_letter vp (r:=r) hj).trans (same j hj)
    by_contra! ge
    obtain ⟨i,eq⟩ := common_frac_power nr.1 (ax.root_primitive a ha) (arc_frac V vp r B) fu (by simp only [arc_length]; omega)
    exact nr.2.2.2 ((mem_root T).1 ((S71b.rotate_back vp eq) ▸ ax.root_rotate a ha _))
  have start : P z.length := by
    obtain ⟨r,rs⟩ := (S47.frac_sub fW hz).letters
    obtain ⟨t,ts⟩ := fz.letters
    exact ⟨r,t,fun j hj => (rs j hj).symm.trans (ts j hj)⟩
  let B := Nat.findGreatest P (V.length+a.length)
  obtain ⟨r,t,hs⟩ : P B := Nat.findGreatest_spec (bound start).le start
  have lo : z.length ≤ B := Nat.le_findGreatest (bound start).le start
  have hi := bound (show P B from ⟨r,t,hs⟩)
  have maximal : ¬ P (B+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self B) hi
  let R := r+V.length
  let S := t+a.length
  have same : Agrees V a R S B := by
    intro j hj
    simpa only [R,S,Nat.add_right_comm r V.length j,Nat.add_right_comm t a.length j,
      pw_add_length] using (hs j hj)
  refine ⟨a,ha,⟨⟨R,S,B,by dsimp [R];omega,by dsimp [S];omega,by omega,hi,same,?_,?_⟩⟩⟩
  · intro eq
    apply maximal
    refine ⟨R-1,S-1,?_⟩
    intro j hj
    cases j with
    | zero => simpa using eq
    | succ j =>
      have hr : R-1+(j+1) = R+j := by dsimp [R];omega
      have ht : S-1+(j+1) = S+j := by dsimp [S];omega
      rw [hr,ht]
      exact same j (by omega)
  · intro eq
    apply maximal
    exact ⟨R,S,fun j hj => by
      by_cases h : j=B
      · simpa [h] using eq
      · exact same j (by omega)⟩

private theorem arc_eq {V a : List α} (vp ap) {r t l : ℕ}
    (eq : Agrees V a r t l) : arc V vp r l = arc a ap t l := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j<l
  · rw [arc_letter vp hj,arc_letter ap hj]; exact eq j hj
  · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by simp;omega)]

variable {m n k : ℕ} {T : TowerFull m n 11 0 (k : ℕ∞)} {V a : Wd m}

private theorem arc_nonperiod (ax : (ctxR T).Axioms) (ha : a∈(ctxR T).Root) (vp)
    {r l i j : ℕ} (room : i+12*a.length ≤ l)
    (shared : FracPower a (arc V vp (r+i) (12*a.length)))
    (index : j+a.length < l)
    (bad : BurnsideOdd.pw V (r+j) ≠ BurnsideOdd.pw V (r+(j+a.length))) :
    ∀ c∈(ctxR T).Root, ¬FracPower c (arc V vp r l) := by
  intro c hc fc
  have sub := arc_sub V vp (r:=r) room
  have eq := ax.root_length_eq ha hc shared (S47.frac_sub fc sub) (by rw [arc_length];exact le_rfl)
  have p := fc.period j (by rw [arc_length,eq];exact index)
  rw [eq,arc_letter vp (by omega : j<l),arc_letter vp index] at p
  exact bad p

theorem agreement_tile (hn : 413≤n) (vp : 0<V.length) (ha : a∈(ctxR T).Root)
    (h : Agreement V a) :
    let i := h.r+12*a.length
    ∀ δ ≤ 11*a.length,
    ∃ (L I R c : Wd m) (x y : Fin m × Bool),
      c∈(ctxR T).Root ∧ arc V vp (i+δ) (2*V.length-δ)=L++[x]++I++[y]++R ∧
      [x]++I++[y]=GapMid.pw c 11 ++ GapMid.pw c 11 ∧
      (∀ b∈(ctxR T).Root, ¬FracPower b (L++[x])) ∧
      (∀ b∈(ctxR T).Root, ¬FracPower b ([y]++R)) := by
  let d := a.length
  let v := V.length
  dsimp only
  intro δ δle
  change δ ≤ 11*d at δle
  let p := 12*d+δ
  let i := h.r+p
  let z := max v h.B
  let u := z-p
  let tail := 2*v-δ-u-22*d
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have ap := (ax.root_primitive a ha).length_pos
  have lo : 35*d ≤ h.B := h.length_lo
  have hi : h.B<v+d := h.length_hi
  have dp : 0<d := ap
  have iz : p+u=z := by dsimp [p,u,z];omega
  have zlo : v ≤ z := le_max_left ..
  have blo : h.B ≤ z := le_max_right ..
  have zhi : z < v+d := by dsimp [z];omega
  have endz : z+22*d ≤ 2*v := by omega
  have within : z-v+22*d ≤ h.B := by dsimp [z];omega
  have total : u+22*d+tail=2*v-δ := by dsimp [tail];omega
  have eqAt {j l : ℕ} (b : j+l≤h.B) :
      arc V vp (h.r+j) l=arc a ap (h.t+j) l := by
    apply arc_eq
    intro t ht
    simpa only [Nat.add_assoc] using h.same (j+t) (by omega)
  have near {l : ℕ} (en : h.B < p+l) :
      ∀ c∈(ctxR T).Root, ¬FracPower c (arc V vp i l) := by
    apply arc_nonperiod ax ha vp (i:=0) (j:=h.B-p-d) (by dsimp [p] at *;omega)
    · rw [Nat.add_zero,show i=h.r+p from rfl,eqAt (by dsimp [p];omega : p+12*a.length≤h.B)]
      exact arc_frac ..
    · change h.B-p-d+d<l; dsimp [p] at *;omega
    · have e : p+(h.B-p-d)=h.B-d := by dsimp [p] at *;omega
      have f : h.B-d+d=h.B := by omega
      change BurnsideOdd.pw V (h.r+p+(h.B-p-d)) ≠ BurnsideOdd.pw V (h.r+p+(h.B-p-d+d))
      rw [Nat.add_assoc,e,show h.r+p+(h.B-p-d+d)=h.r+h.B by omega,h.same _ (by omega : h.B-d<h.B)]
      intro same
      apply h.right
      rw [← same,show h.t+h.B=(h.t+(h.B-d))+a.length by change h.t+h.B=h.t+(h.B-d)+d;omega,pw_add_length]
  have far {j l : ℕ} (start : j < 2*v) (endpt : 2*v+12*d ≤ j+l) :
      ∀ c∈(ctxR T).Root, ¬FracPower c (arc V vp (h.r+j) l) := by
    have shift (s : ℕ) : BurnsideOdd.pw V (s+2*v)=BurnsideOdd.pw V s := by
      rw [show s+2*v=s+V.length+V.length by dsimp [v];omega,pw_add_length,pw_add_length]
    have rp := h.rpos
    have tp := h.tpos
    apply arc_nonperiod ax ha vp (i:=2*v-j) (j:=2*v-1-j) (by change 2*v-j+12*d≤l;omega)
    · apply fracPower_of_letters ap (ρ:=h.t)
      intro t ht
      rw [arc_length] at ht
      rw [arc_letter vp ht,show h.r+j+(2*v-j)+t=(h.r+t)+2*v by omega,shift]
      exact h.same t (by change t<12*d at ht;omega)
    · change 2*v-1-j+d<l;omega
    · rw [show h.r+j+(2*v-1-j)=h.r-1+2*v by omega,shift,
        show h.r+j+(2*v-1-j+a.length)=(h.r+(d-1))+2*v by change h.r+j+(2*v-1-j+d)=(h.r+(d-1))+2*v;omega,shift,
        h.same _ (by omega : d-1<h.B)]
      rw [show h.t+(d-1)=(h.t-1)+a.length by change h.t+(d-1)=h.t-1+d;omega,pw_add_length]
      exact h.left
  let c := a.rotate (h.t+(z-v))
  have middle : arc V vp (i+u) (22*d)=GapMid.pw c 11++GapMid.pw c 11 := by
    rw [← GapMid.pw_add,← arc_power a ap]
    apply arc_eq
    intro t ht
    change t<22*d at ht
    change BurnsideOdd.pw V (h.r+p+u+t)=BurnsideOdd.pw a (h.t+(z-v)+t)
    rw [show h.r+p+u+t=(h.r+((z-v)+t))+V.length by change h.r+p+u+t=h.r+((z-v)+t)+v;omega,pw_add_length,Nat.add_assoc]
    exact h.same _ (by omega)
  let L := arc V vp i u
  let I := arc V vp (i+u+1) (22*d-2)
  let R := arc V vp (i+u+22*d) tail
  obtain ⟨x,ex⟩ : ∃ x, arc V vp (i+u) 1=[x] := List.length_eq_one_iff.mp (arc_length ..)
  obtain ⟨y,ey⟩ : ∃ y, arc V vp (i+u+22*d-1) 1=[y] := List.length_eq_one_iff.mp (arc_length ..)
  have mi : arc V vp (i+u) (22*d)=[x]++I++[y] := by
    rw [show 22*d=1+(22*d-2+1) by omega,arc_add,ex,arc_add,show i+u+1+(22*d-2)=i+u+22*d-1 by omega,ey,List.append_assoc]
  have word : arc V vp i (2*v-δ)=L++[x]++I++[y]++R := by
    rw [← total,arc_add,arc_add,mi]
    simp only [L,R,List.append_assoc,Nat.add_assoc]
  refine ⟨L,I,R,c,x,y,ax.root_rotate _ ha _,by simpa only [i,p,Nat.add_assoc] using word,mi.symm.trans middle,?_,?_⟩
  · have e := near (l:=u+1) (by omega)
    rwa [arc_add,ex] at e
  · have e := far (j:=p+u+22*d-1) (l:=1+tail) (by omega) (by dsimp [p] at *;omega)
    rw [show h.r+(p+u+22*d-1)=i+u+22*d-1 by dsimp [i];omega,arc_add,ey,
      show i+u+22*d-1+1=i+u+22*d by omega] at e
    exact e

theorem agreement_cell (hn : 413≤n) (vp : 0<V.length) (ha : a∈(ctxR T).Root)
    (h : Agreement V a) :
    let i := h.r+12*a.length
    Passes (ctxR T) (V.rotate i) ∧
      arc V vp i (11*a.length)=GapMid.pw (a.rotate (h.t+12*a.length)) 11 := by
  let d := a.length
  let v := V.length
  let p := 12*d
  let i := h.r+p
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have ap := (ax.root_primitive a ha).length_pos
  have lo : 35*d ≤ h.B := h.length_lo
  have hi : h.B<v+d := h.length_hi
  have dp : 0<d := ap
  have eqAt {j l : ℕ} (b : j+l≤h.B) :
      arc V vp (h.r+j) l=arc a ap (h.t+j) l := by
    apply arc_eq
    intro t ht
    simpa only [Nat.add_assoc] using h.same (j+t) (by omega)
  have near {l : ℕ} (en : h.B < p+l) :
      ∀ c∈(ctxR T).Root, ¬FracPower c (arc V vp i l) := by
    apply arc_nonperiod ax ha vp (i:=0) (j:=h.B-p-d) (by dsimp [p] at *;omega)
    · rw [Nat.add_zero,show i=h.r+p from rfl,eqAt (by dsimp [p];omega : p+12*a.length≤h.B)]
      exact arc_frac ..
    · change h.B-p-d+d<l; dsimp [p] at *;omega
    · have e : p+(h.B-p-d)=h.B-d := by dsimp [p] at *;omega
      have f : h.B-d+d=h.B := by omega
      change BurnsideOdd.pw V (h.r+p+(h.B-p-d)) ≠ BurnsideOdd.pw V (h.r+p+(h.B-p-d+d))
      rw [Nat.add_assoc,e,show h.r+p+(h.B-p-d+d)=h.r+h.B by omega,h.same _ (by omega : h.B-d<h.B)]
      intro same
      apply h.right
      rw [← same,show h.t+h.B=(h.t+(h.B-d))+a.length by change h.t+h.B=h.t+(h.B-d)+d;omega,pw_add_length]
  have onetile : arc V vp i v = V.rotate i := by simpa [GapMid.pw,v] using arc_power V vp i 1
  constructor
  ·
    rw [← onetile]
    refine ⟨⟨a.rotate (h.t+p),ax.root_rotate _ ha _,?_⟩,near (by dsimp [p];omega)⟩
    have sub := arc_sub V vp (r:=i) (i:=0) (t:=11*d) (l:=v) (by omega)
    rw [Nat.add_zero,show i=h.r+p from rfl,eqAt (by dsimp [p];omega : p+11*d≤h.B),arc_power] at sub
    exact sub
  · rw [eqAt (by change 12*d+11*d≤h.B;omega),arc_power]

private theorem prefix_guard {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 11)
    (sep : (ctxR T).Sep F) (hd : d ∈ (ctxR T).Root)
    (scan : X++R ∈ S47.SCan (ctxR T) ((n:ℚ)-126))
    (can : X++R' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) (X++R) P u S) (before : P.length < X.length)
    (clear₁ : ∀ i v, OccAt (ctxR T) 58 (X++R) i v → i<X.length → i+v.length ≤ U.length)
    (clear₂ : ∀ i v, OccAt (ctxR T) 58 (X++R') i v → i<X.length → i+v.length ≤ U.length) : False := by
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-126+81 ≤ n; linarith) scan
  obtain ⟨H',fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec k) spec odd (by decide) hn can
  have decision := SelectedNs.two_separator_decision11 T hn eq sep hd H H' turn.1 before clear₁ clear₂
  have win := decision.mp turn.2
  rw [fixed] at win
  exact List.not_mem_nil win

variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
theorem central_clear {W G L I R S : Wd m} {x y : Fin m × Bool} {b : ℕ} {v : Wd m}
    (word : W=G++(L++[x]++I++[y]++R)++S)
    (short : S47.Short (ctxR T) 58 (L++[x]++I++[y]++R))
    (near : ∀ c∈(ctxR T).Root, ¬FracPower c (L++[x]))
    (far : ∀ c∈(ctxR T).Root, ¬FracPower c ([y]++R))
    (high : OccAt (ctxR T) 58 W b v) (early : b < G.length+L.length+I.length+2) :
    b+v.length ≤ G.length+L.length := by
  by_contra! reach
  obtain ⟨c,hc,fc,big⟩ := high.root
  let Q := L++[x]++I++[y]++R
  have size : Q.length=L.length+I.length+2+R.length := by simp only [Q,List.length_append,List.length_singleton];omega
  have total : G.length+Q.length ≤ W.length := by rw [word];change G.length+Q.length ≤ (G++Q++S).length;simp
  by_cases left : b ≤ G.length
  · have eq : W=G++(L++[x])++(I++[y]++R++S) := by simpa only [List.append_assoc] using word
    have sub := win_sub W (i:=b) (l:=v.length) (j:=G.length) (m:=(L++[x]).length)
      left (by simp only [List.length_append,List.length_singleton];omega) high.end_le
    rw [high.win,win_of_eq eq] at sub
    exact near c hc (S47.frac_sub fc sub)
  by_cases right : G.length+Q.length ≤ b+v.length
  · let P := G++L++[x]++I
    have pl : P.length=G.length+L.length+I.length+1 := by simp only [P,List.length_append,List.length_singleton];omega
    have eq : W=P++([y]++R)++S := by simpa only [P,List.append_assoc] using word
    have sub := win_sub W (i:=b) (l:=v.length) (j:=P.length) (m:=([y]++R).length)
      (by omega) (by simp only [List.length_append,List.length_singleton];omega) high.end_le
    rw [high.win,win_of_eq eq] at sub
    exact far c hc (S47.frac_sub fc sub)
  have sub := win_sub W (i:=G.length) (l:=Q.length) (j:=b) (m:=v.length) (by omega) (by omega) total
  change W=G++Q++S at word
  rw [high.win,win_of_eq word] at sub
  exact (Nat.not_lt_of_ge big) (short c hc v sub fc)

theorem long_pair_guard {G L I R J J' d P u S : Wd m} {x y : Fin m × Bool}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413≤n)
    (hd : d∈(ctxR T).Root) (powers : [x]++I++[y]=GapMid.pw d 11 ++ GapMid.pw d 11)
    (short : S47.Short (ctxR T) 58 (L++[x]++I++[y]++R))
    (near : ∀ c∈(ctxR T).Root, ¬FracPower c (L++[x]))
    (far : ∀ c∈(ctxR T).Root, ¬FracPower c ([y]++R))
    (scan : G++(L++[x]++I++[y]++R)++J ∈ S47.SCan (ctxR T) ((n:ℚ)-126))
    (can : G++(L++[x]++I++[y]++R)++J' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) (G++(L++[x]++I++[y]++R)++J) P u S)
    (before : P.length ≤ G.length+L.length) : False := by
  let F := GapMid.pw d 11
  let X := (G++L)++F++F
  have pos := ((hyps T (by omega) (by decide) (by omega)).1.root_primitive d hd).length_pos
  have sz := congrArg List.length powers
  simp only [List.length_append,List.length_singleton,length_pw] at sz
  have xl : X.length=G.length+L.length+I.length+2 := by simp only [X,F,List.length_append,length_pw];omega
  have w (K : Wd m) : X++(R++K)=G++(L++[x]++I++[y]++R)++K := by
    change (G++L++GapMid.pw d 11++GapMid.pw d 11)++(R++K)=_
    simp only [List.append_assoc] at powers ⊢
    rw [← List.append_assoc (GapMid.pw d 11) (GapMid.pw d 11),← powers]
    simp only [List.append_assoc]
  have sep : (ctxR T).Sep F :=
    ⟨F,d,hd,⟨11,List.infix_refl _⟩,List.infix_refl _,by rw [length_pw];exact le_rfl⟩
  apply prefix_guard T spec odd hn (X:=X) (U:=G++L) (F:=F) (R:=R++J) (R':=R++J') rfl sep hd
    (by rwa [w]) (by rwa [w]) (by rw [w];exact turn) (by omega)
  all_goals
    intro b v oc early
    rw [List.length_append]
    exact central_clear T (w _) short near far oc (by omega)

def Protected (Y : Wd m) : Prop :=
  ∃ (L I R c : Wd m) (x y : Fin m × Bool),
    c∈(ctxR T).Root ∧ Y=L++[x]++I++[y]++R ∧
    [x]++I++[y]=GapMid.pw c 11 ++ GapMid.pw c 11 ∧
    (∀ b∈(ctxR T).Root, ¬FracPower b (L++[x])) ∧
    (∀ b∈(ctxR T).Root, ¬FracPower b ([y]++R)) ∧ S47.Short (ctxR T) 58 (Y)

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
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413≤n)
    (block : Protected T Y)
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-126)) (can : A∈(rankData T (tieCR T) (T.dec k)).Can)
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
  apply long_pair_guard T spec odd hn hc pow (by change S47.Short _ 58 Q; rwa [←w]) near far scan can turn
  simp only [G,List.length_append,List.length_take,Nat.min_eq_left bound]
  omega

end BurnsideOdd.LayoutAnchors
