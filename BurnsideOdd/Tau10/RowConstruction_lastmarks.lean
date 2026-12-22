import BurnsideOdd.Tau10.RowConstruction_jointcaps

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

theorem consecutive_marks (I : Span) (K : ℕ) (size : (I.marks w).card=K+1) :
    ∃ i, I.marks w=Finset.Icc i (i+K) := by
  obtain ⟨i,gi,lo,hi⟩ := mark_span (w:=w) I K (by omega)
  refine ⟨i,(Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro z hz
    obtain ⟨iz,ze⟩ := Finset.mem_Icc.mp hz
    apply Finset.mem_filter.mpr
    have g : z ∈ grid w := by rw [grid_eq,Finset.mem_range] at gi ⊢; omega
    exact ⟨g,lo.trans (start_mono w iz), (Nat.add_le_add_right (start_mono w ze) _).trans hi⟩
  · rw [Nat.card_Icc,size]; omega

structure LastThree (a : Layout w) (r : Bool) where
  i : ℕ
  j : ℕ
  t : ℕ
  order : if r then i=j+1 ∧ t=i+1 else j=i+1 ∧ i=t+1
  pen : i ∈ (a.arm r).marks w
  last : j ∈ (a.arm r).marks w
  third : t ∈ (a.arm r).marks w
  inner : ∀ z ∈ (a.arm r).marks w, if r then j ≤ z else z ≤ j
  prior : ∀ z ∈ (a.arm r).marks w, z≠i → z≠j → z≠t →
    offset a r z + w.mark.length ≤ offset a r t

theorem last_three (r : Bool) (many : 3≤((a.arm r).marks w).card) : Nonempty (LastThree a r) := by
  let K := ((a.arm r).marks w).card-1
  have size : ((a.arm r).marks w).card=K+1 := by dsimp [K]; omega
  obtain ⟨p,eq⟩ := consecutive_marks (a.arm r) K size
  have space {i j : ℕ} (h : i<j) : start w i+w.mark.length ≤ start w j := by
    have := start_mono w (show i+1≤j by omega); rw [start_step] at this; have := lap_length w; omega
  have mm {i : ℕ} : i ∈ (a.arm r).marks w ↔ p ≤ i ∧ i ≤ p+K := by rw [eq,Finset.mem_Icc]
  cases r
  · let j := p+K
    have ij : j-1 ∈ (a.arm false).marks w := mm.mpr (by dsimp [j]; omega)
    have tj : j-2 ∈ (a.arm false).marks w := mm.mpr (by dsimp [j]; omega)
    refine ⟨⟨j-1,j,j-2,by simp only [Bool.false_eq_true,ite_false]; dsimp only [j]; omega,ij,mm.mpr (by dsimp [j]; omega),tj,?_,?_⟩⟩
    · intro z hz; exact (mm.mp hz).2
    · intro z hz hi he ht
      have zz := (mm.mp hz).2
      have pr := space (show z<j-2 by dsimp only [j] at *; omega)
      have lo := (Finset.mem_filter.mp hz).2.1
      simp only [offset,Bool.false_eq_true,ite_false]; omega
  · have ij : p+1 ∈ (a.arm true).marks w := mm.mpr (by omega)
    have tj : p+2 ∈ (a.arm true).marks w := mm.mpr (by omega)
    refine ⟨⟨p+1,p,p+2,by simp,ij,mm.mpr (by omega),tj,?_,?_⟩⟩
    · intro z hz; exact (mm.mp hz).1
    · intro z hz hi he ht
      have zz := (mm.mp hz).1
      have pr := space (show p+2<z by omega)
      have up := (Finset.mem_filter.mp hz).2.2
      simp only [offset,ite_true]; omega

open private block_prefix from BurnsideOdd.Tau10.RowConstruction_block in
theorem last_pattern (floor : 377 ≤ n) (r : Bool) (h : LastThree a r) :
    ∃ H Y M G root : Wd m, PatD (ctxR s.val) Y M G root ∧ M.length=w.mark.length ∧
      H++Pat Y M 2 <+: a.rawWord r ∧ H++Pat Y M 2 <+: a.operand r ∧
      H.length=(readerMark a r h.t).lo ∧ H.length+Y.length=(readerMark a r h.i).lo ∧
      H.length+2*Y.length=(readerMark a r h.j).lo := by
  have sets := h.order
  have mem (z) (zm : z ∈ (a.arm r).marks w) := Finset.mem_filter.mp zm
  obtain ⟨gt,lt₀,ut⟩ := mem _ h.third
  obtain ⟨gi,li,ui⟩ := mem _ h.pen
  obtain ⟨gj,lj,uj⟩ := mem _ h.last
  have pos := mark_pos w
  have D := pattern (w:=w) floor
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨lz,rz⟩ := raw_ends a
  have e (z) (mem : z ∈ (a.arm r).marks w) := (mark_coords a r mem).1
  have mp := (mark_coords a r h.pen).2.1
  have ml := (mark_coords a r h.last).2.1
  obtain ⟨b0,b6⟩ := bd_ends a
  have step (i : ℕ) : start w (i+2)=start w i+2*w.V.length := by simp [start,Nat.add_mul,Nat.add_assoc]
  cases r
  · obtain ⟨ji,it⟩ : h.j=h.i+1 ∧ h.i=h.t+1 := sets
    have jt : h.j=h.t+2 := by omega
    have next : start w h.i=start w h.t+w.V.length := by rw [it,start_step]
    have endp : start w h.j=start w h.t+2*w.V.length := by rw [jt,step]
    have xy : start w h.t<start w h.j+w.mark.length := by omega
    have read := arm_read a false false lt₀ xy uj
    simp only [Bool.false_eq_true,ite_false] at read
    have grid := grid_run h.t 2 (jt ▸ gj)
    rw [←jt] at grid
    have a0 := e h.t h.third
    have a1 := e h.i h.pen
    have a2 := e h.j h.last
    simp only [offset,Bool.false_eq_true,ite_false] at a0 a1 a2
    let z := (readerMark a false h.t).lo
    have len : (Pat (w.V.rotate w.kr) w.mark 2).length=2*w.V.length+w.mark.length := by rw [length_pat,List.length_rotate]
    have stop : a.armOrigin false+(start w h.j+w.mark.length-(a.arm false).lo)=z+(Pat (w.V.rotate w.kr) w.mark 2).length := by dsimp only [z]; omega
    rw [←a0,stop] at read
    have space := reader_mark_bound a false h.last
    change _ ≤ a.p.near.length at space
    obtain ⟨H,sz,zz,aa⟩ := block_prefix lz a.sharedL (p:=z) (by dsimp only [z]; omega) (read.symm.trans grid)
    refine ⟨H,_,_,_,_,D,rfl,zz,aa,sz,?_,?_⟩ <;> rw [sz,List.length_rotate] <;> dsimp only [z] <;> omega
  · obtain ⟨ij,ti⟩ : h.i=h.j+1 ∧ h.t=h.i+1 := sets
    have tj : h.t=h.j+2 := by omega
    have next : start w h.i=start w h.j+w.V.length := by rw [ij,start_step]
    have endp : start w h.t=start w h.j+2*w.V.length := by rw [tj,step]
    have xy : start w h.j<start w h.t+w.mark.length := by omega
    have read := arm_read a true false lj xy ut
    simp only [ite_true] at read
    have grid := grid_run h.j 2 (tj ▸ gt)
    rw [←tj] at grid
    rw [grid,flip_run floor] at read
    have a0 := e h.t h.third
    have a1 := e h.i h.pen
    have a2 := e h.j h.last
    simp only [offset,ite_true] at a0 a1 a2
    let z := (readerMark a true h.t).lo
    let Y := FreeGroup.invRev (w.G++w.mark)
    let M := FreeGroup.invRev w.mark
    have yl : Y.length=w.V.length := by rw [FreeGroup.invRev_length,List.length_append,Nat.add_comm]; exact lap_length w
    have mlen : M.length=w.mark.length := FreeGroup.invRev_length
    have len : (Pat Y M 2).length=2*w.V.length+w.mark.length := by rw [length_pat,yl,mlen]
    have stop : a.armOrigin true+((a.arm true).hi-start w h.j)=z+(Pat Y M 2).length := by dsimp only [z]; omega
    rw [←a0,stop] at read
    have space := reader_mark_bound a true h.last
    change _ ≤ a.p.far.length at space
    have room : z+(Pat Y M 2).length ≤ (FreeGroup.invRev a.p.far).length := by rw [FreeGroup.invRev_length]; dsimp only [z]; omega
    obtain ⟨H,sz,zz,aa⟩ := block_prefix (flip_sub rz) (flip_sub a.sharedR) room read.symm
    have pat := patD_inv s.val ax D
    simp only [ctxR_winv] at pat
    refine ⟨H,Y,M,_,_,pat,mlen,zz,aa,sz,?_,?_⟩ <;> rw [sz,yl] <;> dsimp only [z] <;> omega

end BurnsideOdd.TenRows.RowConstruction
