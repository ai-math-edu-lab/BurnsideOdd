import BurnsideOdd.Tau10.RankPlacement_bounds

namespace BurnsideOdd.RankPlacement

open Sp12R RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12D Sp12X Sp12Y Sp12Z

variable {m n : ℕ}

theorem terminal_origin (gi : GapIso10 m n) (s : Final5.Stage3 m n 10 1) (odd : n % 2 = 1) (hn : 377 ≤ n)
    {X A L P u S : Wd m}
    (scan : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115))
    (can : A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can)
    (pX : L <+: X) (pA : L <+: A) (turn : Turned s.val (tieCR s.val) X P u S)
    (inL : P.length + u.length < L.length)
    {z : ℕ} {v : Wd m} (ov : OccAt (ctxR s.val) 53 X z v) (hz : P.length ≤ z)
    (zend : z + v.length < L.length)
    (zlast : ∀ i w, OccAt (ctxR s.val) 53 X i w → z < i → L.length ≤ i + w.length) :
    ∃ r, r ≤ L.length ∧ (r = L.length ∨
      ∃ U, (OccAt (ctxR s.val) 53 X r U ∨ OccAt (ctxR s.val) 53 A r U) ∧
        z < r ∧ L.length ≤ r + U.length) ∧
      P719a.Lr (seg X (z + v.length) r) := by
  classical
  by_contra hno
  push_neg at hno
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have K := ctxR_std s.val (by decide) (by omega)
  have hτ : (ctxR s.val).τ + 1 ≤ 53 := by rw [ctxR_τ]; norm_num
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74 ≤ n; linarith) scan
  obtain ⟨H', -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  have ord := TState.ofWord_sorted K.ax H
  have ord' := TState.ofWord_sorted K.ax H'
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have tL : (L ++ R).take L.length = L := List.take_left
  have two : ¬ P719a.Lr (seg (L ++ R) (z + v.length) L.length) :=
    hno _ le_rfl (Or.inl rfl)
  have two' : ¬ P719a.Lr (L.drop (z + v.length)) := by
    intro h; apply two; unfold seg; rw [tL]; exact h
  apply no_transfer10 gi s odd hn scan can turn (X₀ := L) (List.prefix_append _ _)
    (List.prefix_append _ _) inL ov hz zend two'
  · intro q su
    obtain ⟨w, ow⟩ := OccAt.of_label K.ax H (succOf_mem _ su)
    have zq := ofWord_succOf_lt _ ord su
    by_cases hq : q < L.length
    · exact hno q hq.le (Or.inr ⟨w, Or.inl ow, zq, zlast q w ow zq⟩)
    · intro hlr
      exact two (P719a.lr_infix hlr (seg_sub _ le_rfl (by omega)))
  · intro q su
    obtain ⟨w, ow⟩ := OccAt.of_label K.ax H' (succOf_mem _ su)
    have zq := ofWord_succOf_lt _ ord' su
    by_cases hq : q < L.length
    · have reach : L.length ≤ q + w.length := by
        by_contra hlt
        push_neg at hlt
        have := zlast q w (occ_common10 ow hlt) zq
        omega
      rw [← seg_common (R := R) _ hq.le]
      exact hno q hq.le (Or.inr ⟨w, Or.inr ow, zq, reach⟩)
    · intro hlr
      apply two
      rw [seg_common (R' := R') _ le_rfl]
      exact P719a.lr_infix hlr (seg_sub _ le_rfl (by omega))

theorem left_origin (s : Final5.Stage3 m n 10 1) (odd : n%2=1) (hn : 377≤n)
    {X A L P u S I : Wd m} {pp α : ℕ}
    (scan : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115))
    (can : A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can)
    (pX : L <+: X) (pA : L <+: A) (turn : Turned s.val (tieCR s.val) X P u S)
    (run : P719a.Lr I) (cut : S = I ++ X.drop pp)
    (pa : pp ≤ α) (al : α < L.length)
    (stream : S47.Short (ctxR s.val) 53 (seg X α L.length)) :
    ∃ (r : ℕ) (near gap : Wd m),
      r ≤ L.length ∧ seg X α L.length = near ++ gap ++ seg X (max α r) L.length ∧
      PeriodSlot (ctxR s.val) near ∧ (pp = α → near = []) ∧ P719a.Lr gap ∧
      (r = L.length ∨ ∃ U, (OccAt (ctxR s.val) 53 X r U ∨ OccAt (ctxR s.val) 53 A r U) ∧
        P.length < r ∧ L.length ≤ r+U.length) := by
  classical
  have lx := pX.length_le
  have xeq := turn.1.1
  have base := congrArg List.length xeq
  rw [cut] at base
  simp only [List.length_append,List.length_drop] at base
  have pg : P.length+u.length+I.length = pp := by omega
  have ou : OccAt (ctxR s.val) 53 X P.length u := ⟨P,S,turn.1,rfl⟩
  let Str := fun t => ∃ v, OccAt (ctxR s.val) 53 X t v ∧ t+v.length<L.length
  have st : Str P.length := ⟨u,ou,by omega⟩
  let z := Nat.findGreatest Str L.length
  have pz : P.length ≤ z := Nat.le_findGreatest (by omega) st
  obtain ⟨v,ov,ze⟩ : Str z := Nat.findGreatest_spec (P:=Str) (by omega : P.length≤L.length) st
  have last : ∀ i w, OccAt (ctxR s.val) 53 X i w → z < i → L.length ≤ i+w.length := by
    intro i w ow zi
    by_contra! small
    have := Nat.le_findGreatest (P:=Str) (by omega : i≤L.length) (show Str i from ⟨w,ow,small⟩)
    omega
  obtain ⟨r,rl,origin,gap⟩ := terminal_origin (gapIso10 odd hn) s odd hn scan can pX pA turn
    (by omega) ov pz ze last
  let j := max α r
  let h := min j (max α (z+v.length))
  have aj : α≤j := le_max_left ..
  have jl : j≤L.length := max_le al.le rl
  have ah : α≤h := le_min aj (le_max_left ..)
  have hj : h≤j := min_le_left ..
  obtain ⟨b,hb,fb,_⟩ := ov.root
  have pos := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
  have large : StrictLarge10 m n := strictLarge_of10 odd hn (smallVerdict_of10 hn (hatMatched10 odd hn))
    (smallAdjRun_proved10 odd hn)
  have hit (ha : α<h) : z<α ∧ pp<α := by
    have hz : P.length<z := by
      by_contra! e
      have e' : z = P.length := by omega
      have eq := OccAt.unique ou (e' ▸ ov)
      have : h ≤ max α (z + v.length) := min_le_right ..
      rw [e',←eq] at this
      omega
    obtain ⟨c,hc,fc,big⟩ := large s scan can pX pA turn (by omega) ov hz ze
    have no : z<α := by
      by_contra! early
      have occ := seg_occ10 ov
      have sh := stream c hc v (occ ▸ S71d.seg_sub X early ze.le) fc
      omega
    refine ⟨no,?_⟩
    by_contra! atcut
    have eq : pp=α := by omega
    have after : win X (P.length+u.length) (L.length-(P.length+u.length)) = I++seg X α L.length := by
      have spell : X=(P++u)++(I++seg X α L.length)++X.drop L.length := by
        calc
          X = P++u++(I++X.drop α) := by rw [←eq,←cut];exact xeq
          _ = _ := by rw [← S71d.seg_drop X al.le];simp only [List.append_assoc]
      have := win_of_eq spell
      rw [List.length_append] at this
      have lens := S71d.length_seg X lx (i:=α)
      rw [show L.length-(P.length+u.length)=(I++seg X α L.length).length by simp only [List.length_append,lens];omega]
      exact this
    have sh := (run_one_short10 s.val hn run).append stream
    rw [←after] at sh
    have := guard_entry_bound10 s.val pos ou ov hz hc fc sh ze.le lx
    omega
  have nilroot : PeriodSlot (ctxR s.val) [] := ⟨b,hb,0,List.nil_infix⟩
  refine ⟨r,seg X α h,seg X h j,rl,?_,?_,?_,?_,?_⟩
  · rw [GapMid.seg_append X ah hj (jl.trans lx), GapMid.seg_append X aj jl lx]
  · by_cases h1 : α < h
    · have h2 : h ≤ z+v.length := by have := min_le_right j (max α (z+v.length)); change min j _ ≤ _; dsimp [h] at h1;omega
      exact ⟨b,hb,S47.frac_sub fb (seg_occ10 ov ▸ S71d.seg_sub X (hit h1).1.le h2)⟩
    · rw [GapMid.seg_empty X (by omega)]; exact nilroot
  · intro eq
    apply GapMid.seg_empty
    by_contra! h1
    exact (hit h1).2.ne eq
  · by_cases hj' : h < j
    · have start : z+v.length≤h := by dsimp [h] at hj' ⊢;omega
      have stop : j≤r := by dsimp [h,j] at hj' ⊢;omega
      exact P719a.lr_infix gap (S71d.seg_sub X start stop)
    · rw [GapMid.seg_empty X (by omega)];exact P719a.lr_nil
  · exact origin.imp_right (fun ⟨U,o,lt,e⟩ => ⟨U,o,by omega,e⟩)

end BurnsideOdd.RankPlacement
