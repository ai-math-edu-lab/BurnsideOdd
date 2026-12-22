import BurnsideOdd.Tau11.AssemblyGeometryData
import BurnsideOdd.Tau10.RankPlacement_rankTwo

namespace BurnsideOdd.RankPlacement

open AssemblyGeometry GapMid S71

variable {α : Type*} [DecidableEq α]

private theorem firstEdge (x y : α) (u : List α) : changes x u ≤ changes y u+1 := by
  cases u with
  | nil => simp [changes]
  | cons a t => simp only [changes]; split <;> split <;> omega

theorem one_lap (z x : α) {b u : List α} (bp : 0<b.length) (f : FracPower b u)
    (len : u.length≤b.length) : changes x u ≤ cyclicChanges z b+1 := by
  obtain ⟨i,p⟩ := L617.frac_prefix_rot bp f 1 (by omega)
  have pp : u <+: b.rotate i := by
    simpa [GapMid.pw] using p
  obtain ⟨r,eq⟩ := pp
  have h := firstEdge x ((b.rotate i).getLastD z) u
  have sum := changes_append ((b.rotate i).getLastD z) u r
  rw [eq] at sum
  have cyc := cycle_rotate z b i
  unfold cyclicChanges at cyc ⊢
  omega

theorem ten_density (z : α) {b V : List α} {j : ℕ} (bp : 0<b.length)
    (f : FracPower b (V.rotate j)) (len : 10*b.length≤V.length) :
    10*cyclicChanges z b ≤ cyclicChanges z V+1 := by
  let Y := V.rotate j
  let u := Y.take (10*b.length)
  have yl : Y.length=V.length := List.length_rotate _ _
  have ul : u.length=10*b.length := by simp [u,List.length_take,yl,Nat.min_eq_left len]
  have up : u <+: Y := List.take_prefix ..
  have fu := S47.frac_sub f up.isInfix
  obtain ⟨i,p⟩ := L617.frac_prefix_rot bp fu 10 (by rw [ul])
  have eq : u=GapMid.pw (b.rotate i) 10 :=
    p.eq_of_length (by rw [ul,length_flatten_replicate,List.length_rotate])
  obtain ⟨r,yr⟩ := up
  have a := firstEdge ((b.rotate i).getLastD z) (Y.getLastD z) u
  have bnd := changes_append (Y.getLastD z) u r
  rw [yr] at bnd
  rw [eq,changes_laps _ (last_idem z _)] at a
  have c := cycle_rotate z b i
  have v : cyclicChanges z Y = cyclicChanges z V := cycle_rotate z V j
  rw [eq] at bnd
  unfold cyclicChanges at c v ⊢
  omega

theorem long_tile_cost (z x : α) {b V t r : List α} {j : ℕ}
    (bp : 0<b.length) (eq : t=V.rotate j ++ r) (f : FracPower b r) (len : r.length≤b.length) :
    changes x t ≤ cyclicChanges z V + cyclicChanges z b + 2 := by
  rw [eq,changes_append]
  have h := firstEdge x ((V.rotate j).getLastD z) (V.rotate j)
  have a := one_lap z ((V.rotate j).getLastD x) bp f len
  have c := cycle_rotate z V j
  unfold cyclicChanges at c a ⊢
  omega

open RankR Sp12X WindowBranches

open private two_changes infix_cost from BurnsideOdd.Tau11.AssemblyGeometryData in
theorem mark_changes10 {V a : List α} {j : ℕ} (z : α) (mark : GapMid.pw a 10 <:+: V.rotate j)
    (prim : Primitive a) (len : 2 ≤ a.length) : 19 ≤ cyclicChanges z V := by
  have count := two_changes z prim len
  have bound := infix_cost ((V.rotate j).getLastD z) (a.getLastD z) mark
  rw [changes_laps _ (last_idem z a)] at bound
  change 10 * cyclicChanges z a ≤ cyclicChanges z (V.rotate j) + 1 at bound
  rw [cycle_rotate] at bound
  omega

variable {m n : ℕ} {s : Final5.Stage3 m n 10 1}

private theorem bounds_except (ts : List (Wd m × Bool)) {u : Wd m}
    (tag : (u,true) ∈ ts) {c K : ℕ}
    (lim : (ts.filter Prod.snd).length ≤ 5) (len : ts.length ≤ 14)
    (caps : ∀ t ∈ ts, ∀ x, changes x t.1 ≤ (if t.2 then 2*c else 0)+1)
    (special : ∀ x, changes x u ≤ K) (z : Fin m × Bool) :
    changes z (ts.map Prod.fst).flatten ≤ 8*c+13+K := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp tag
  let a := (l.map Prod.fst).flatten
  let b := (r.map Prod.fst).flatten
  have hl := changes_cover l c (fun t ht => caps t (by simp [ht])) z
  have hr := changes_cover r c (fun t ht => caps t (by simp [ht])) (u.getLastD (a.getLastD z))
  have hs := special (a.getLastD z)
  simp only [List.filter_append,List.filter_cons_of_pos (by rfl : (u,true).2=true),
    List.length_append,List.length_cons] at lim len
  have budget := Nat.mul_le_mul_right (2*c)
    (show (l.filter Prod.snd).length + (r.filter Prod.snd).length ≤ 4 by omega)
  rw [Nat.add_mul] at budget
  change changes z _ ≤ _
  simp only [List.map_append,List.map_cons,List.flatten_append,List.flatten_cons,changes_append]
  change changes z a + (changes (a.getLastD z) u + changes (u.getLastD (a.getLastD z)) b) ≤ _
  change changes z a ≤ _ at hl
  change changes _ b ≤ _ at hr
  omega

open private two_changes from BurnsideOdd.Tau11.AssemblyGeometryData in
theorem tile_bounds (floor : 377≤n) (w : WindowBranches.Window s)
    (ts : List (Wd m × Bool)) (word : (ts.map Prod.fst).flatten = GapMid.pw w.V 10)
    (len : ts.length≤14) (lim : (ts.filter Prod.snd).length≤5)
    (ok : ∀ t ∈ ts, if t.2 then PeriodSlot (ctxR s.val) t.1 else P719a.Lr t.1) :
    (ts.filter Prod.snd).length = 5 ∧ ∀ u, (u,true) ∈ ts →
      w.V.length < u.length ∧ ∀ b ∈ (ctxR s.val).Root, FracPower b u → u.length < 11*b.length := by
  have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
  have nr := w.pre.2.1
  have data := w.pre.2.2.1
  have pat := Loc4.patD_rotV s.val ax nr data
  have mark : GapMid.pw (w.a₀++w.a₁) 10 <:+: w.V.rotate w.kr :=
    pat.pow.trans (pat.eq ▸ (List.prefix_append _ _).isInfix)
  have vp := nr.1.length_pos
  let z := w.V[0]'vp
  let c := cyclicChanges z w.V
  have low : 19≤c := mark_changes10 z mark (ax.root_primitive _ data.1)
    (Low.root_len_two s.val (by omega) data.1)
  have nonroot : w.V ∉ (ctxR s.val).Root := fun h => nr.2.2.2 ((RankR.mem_root s.val).1 h)
  have stream (t) (ht : t ∈ ts) : FracPower w.V t.1 := by
    obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp ht
    refine ⟨10,(l.map Prod.fst).flatten,(r.map Prod.fst).flatten,?_⟩
    change _ = GapMid.pw w.V 10
    rw [← word, eq]
    simp [List.append_assoc]
  have caps (t) (ht : t ∈ ts) (x) : changes x t.1 ≤ (if t.2 then 2*c else 0)+1 := by
    have ty := ok t ht
    cases hb : t.2 <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true, zero_add] at ty ⊢
    · exact unary_changes x ty
    · obtain ⟨b,hb',frac⟩ := ty
      exact short_periodic_changes z x vp (stream t ht)
        (S71b.frac_window_lt_two ax nr.1 nonroot data.1 mark hb' (stream t ht) frac).le
  have total : changes (w.V.getLastD z) (ts.map Prod.fst).flatten = 10*c := by
    rw [word,changes_laps _ (last_idem z w.V)]
    rfl
  constructor
  · have bound := changes_cover ts c caps (w.V.getLastD z)
    rw [total] at bound
    by_contra ne
    have := Nat.mul_le_mul_right (2*c) (show (ts.filter Prod.snd).length≤4 by omega)
    omega
  intro u tag
  have fv := stream (u,true) tag
  change FracPower w.V u at fv
  have big : w.V.length < u.length := by
    by_contra! small
    have h := bounds_except ts tag lim len caps (fun x => one_lap z x vp fv small) (w.V.getLastD z)
    rw [total] at h
    dsimp only [c] at *
    omega
  refine ⟨big,?_⟩
  intro b hb fb
  have bp := ax.root_primitive b hb
  have cost := two_changes z bp (Low.root_len_two s.val (by omega) hb)
  have fw : u.length < w.V.length + b.length := by
    by_contra! e
    obtain ⟨i,ei⟩ := common_frac_power bp nr.1 fb fv (by omega)
    exact nonroot (ei ▸ ax.root_rotate b hb i)
  by_contra! long
  let p := u.take w.V.length
  let r := u.drop w.V.length
  have ps : p.length = w.V.length := by simp [p,Nat.min_eq_left big.le]
  have rs : r.length < b.length := by simp only [r,List.length_drop];omega
  have sub : p <+: u := List.take_prefix ..
  obtain ⟨j,pj⟩ := L617.frac_prefix_rot vp (S47.frac_sub fv sub.isInfix) 1 (by rw [ps];omega)
  have rot : p = w.V.rotate j := by
    exact (show p <+: w.V.rotate j by simpa using pj).eq_of_length (by simp [ps])
  have density := ten_density z bp.length_pos (rot ▸ S47.frac_sub fb sub.isInfix) (by omega)
  have spell : u=w.V.rotate j ++ r := by rw [←rot];exact (List.take_append_drop ..).symm
  have estimate := bounds_except ts tag lim len caps
    (fun x => long_tile_cost z x bp.length_pos spell (S47.frac_sub fb (List.drop_suffix ..).isInfix) rs.le)
    (w.V.getLastD z)
  rw [total] at estimate
  dsimp only [c] at *
  omega

end BurnsideOdd.RankPlacement
