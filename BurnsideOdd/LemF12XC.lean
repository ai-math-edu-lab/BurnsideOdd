import BurnsideOdd.LemF12XB

namespace BurnsideOdd.LemF12X

open RankCtx S71 S71b S71c Ind Shifts12

variable {α : Type*}

theorem turned_square {D : SideSys ℕ α} (hD : D.Ax) {w p q : ℕ}
    (hw : succOf w D.labels = some p) (hp : succOf p D.labels = some q) :
    D.slen p [p] + D.slen p [w,p,q] = D.slen p [w,p] + D.slen p [p,q] := by
  have mw := succOf_mem_self _ hw
  have mp := succOf_mem _ hw
  have mq := succOf_mem _ hp
  have nwp := succOf_ne _ hD.nodup hw
  have npq := succOf_ne _ hD.nodup hp
  have nwq := LemF12.ne_two hD.nodup hw hp
  have cfg := LemF12.c3_cfg mw mp mq nwp nwq npq
  have c1 : D.Cfg [p] := cfg false true false
  have c2 : D.Cfg [w,p] := cfg true true false
  have c3 : D.Cfg [p,q] := cfg false true true
  have c4 : D.Cfg [w,p,q] := cfg true true true
  obtain ⟨z₁, _, s₁⟩ := hD.exists_side mp c1.1
  obtain ⟨z₂, _, s₂⟩ := hD.exists_side mp c2.1
  obtain ⟨z₃, _, s₃⟩ := hD.exists_side mp c3.1
  obtain ⟨z₄, _, s₄⟩ := hD.exists_side mp c4.1
  rw [SideSys.slen_eq hD mp c1 s₁, SideSys.slen_eq hD mp c2 s₂,
      SideSys.slen_eq hD mp c3 s₃, SideSys.slen_eq hD mp c4 s₄]
  exact hD.additive hw hp c1.1 c2.1 c3.1 c4.1 c1.2 c2.2 c3.2 c4.2 (by simp) (by simp)
    (by simp) (by simp [nwp,nwq]) (by simp) (by simp [npq.symm,nwq.symm]) (by simp)
    s₁ s₂ s₃ s₄

theorem combine {D : SideSys ℕ α} (hD : D.Ax) {w p q t : ℕ} {σ : List ℕ}
    (hw : succOf w D.labels = some p) (hp : succOf p D.labels = some q)
    (hq : succOf q D.labels = some t) (cfgσ : D.Cfg σ) (mp : p ∈ σ) (mq : q ∈ σ)
    (hs : ∀ {z z' B B'}, D.Side [p] p z B → D.Side [q] q z' B' → z = z')
    (hl : ∀ {z z' B B'}, D.Side [w,p] p z B → D.Side [p,q] q z' B' → z = z')
    (hr : ∀ {z z' B B'}, D.Side [p,q] p z B → D.Side [q,t] q z' B' → z = z')
    {z B} (hz : D.Side σ p z B) :
    ∃ s : Bool, ∀ z' B', D.Side (if s then [p,q,t] else [q,t]) q z' B' → z.length = z'.length := by
  have nwp := succOf_ne _ hD.nodup hw
  have npq := succOf_ne _ hD.nodup hp
  have nqt := succOf_ne _ hD.nodup hq
  have nwq := LemF12.ne_two hD.nodup hw hp
  have npt := LemF12.ne_two hD.nodup hp hq
  have mw := succOf_mem_self _ hw
  have lp := succOf_mem _ hw
  have lq := succOf_mem _ hp
  have lt' := succOf_mem _ hq
  have c := LemF12.c3_cfg mw lp lq nwp nwq npq
  have d := LemF12.c3_cfg lp lq lt' npq npt nqt
  have conv {γ δ : List ℕ} (cg : D.Cfg γ) (cd : D.Cfg δ)
      (h : ∀ {v v' b b'}, D.Side γ p v b → D.Side δ q v' b' → v = v') :
      D.slen p γ = D.slen q δ := by
    obtain ⟨v, b, sv⟩ := hD.exists_side lp cg.1
    obtain ⟨v', b', sv'⟩ := hD.exists_side lq cd.1
    rw [SideSys.slen_eq hD lp cg sv, SideSys.slen_eq hD lq cd sv', h sv sv']
  have es : D.slen p [p] = D.slen q [q] := conv (c false true false) (d false true false) hs
  have el : D.slen p [w,p] = D.slen q [p,q] := conv (c true true false) (d true true false) hl
  have er : D.slen p [p,q] = D.slen q [q,t] := conv (c false true true) (d false true true) hr
  have ez := SideSys.slen_eq hD lp cfgσ hz
  by_cases h : w ∈ σ
  · refine ⟨true, ?_⟩
    intro z' B' hz'
    have ez' := SideSys.slen_eq hD lq (d true true true) hz'
    have ec : D.slen p σ = D.slen p [w,p,q] := LemF12.slen3 hD hw hp cfgσ (c true true true)
      (by simp [h]) (by simp [mp]) (by simp [mq])
    have a := turned_square hD hw hp
    have b := turned_square hD hp hq
    change D.slen q [p,q,t] = z'.length at ez'
    omega
  · refine ⟨false, ?_⟩
    intro z' B' hz'
    have ez' := SideSys.slen_eq hD lq (d false true true) hz'
    have ec : D.slen p σ = D.slen p [p,q] := LemF12.slen3 hD hw hp cfgσ (c false true true)
      (by simp [h,nwp,nwq]) (by simp [mp]) (by simp [mq])
    exact ez.symm.trans (ec.trans (er.trans ez'))

theorem leftTermAt {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))
    (hC : (RankR.ctxR T).Axioms) : LeftTermAt T := by
  intro W Pre Y Post u a N p r kind seq σ hW _ _ _ H hc hp hpv hend hocc _ hr e1 e2 e3 _ hpre
    _ _ ha hf hv m0 m1 _ z B hz
  let C := RankR.ctxR T
  let D := sysW T W
  let w := pt seq r
  let q := p+Y.length
  let t := q+Y.length
  have et : t = p+2*Y.length := by dsimp [t,q]; omega
  have hS : C.S ≤ C.τ := le_rfl
  have hD : D.Ax := H.sysAx hC
  have o0 : OccAt C (5*τ+3) W p u := by simpa using hocc 0 (by omega)
  have o1 : OccAt C (5*τ+3) W q u := by simpa [q] using hocc 1 (by omega)
  have o2 : OccAt C (5*τ+3) W t u := by rw [et]; exact hocc 2 (by omega)
  have sw : succOf w D.labels = some p := by rw [← e1]; exact succ_cand hC H hc (j := r) (by omega)
  have sp : succOf p D.labels = some q := by
    dsimp [q]; rw [← e2, ← e1]; exact succ_cand hC H hc (j := r+1) (by omega)
  have sq : succOf q D.labels = some t := by
    rw [et]; dsimp [q]; rw [← e3, ← e2]; exact succ_cand hC H hc (j := r+2) (by omega)
  obtain ⟨v, ow⟩ := OccAt.of_label hC H (succOf_mem_self _ sw)
  have hreach := predecessor_reaches hC H hS hW hc (r := r) (by omega) e1 ow o0 ha hf hpv
    (by omega) hv
  change Pre.length + (C.τ+1)*a.length < w+v.length at hreach
  have he := clipped_end hC H hW ow o0 ha hf hpre hp hpv (by omega) hv hreach.le
  have lm := visible_mark hC hS hW o0 ha hf hpv (by omega) hv
  have pq := h71_lt_of_succ hC H sp
  obtain ⟨M, e, heRoot, hSep, hR₁, hR₂⟩ := h71_right_dec hC H hW o0 o1 o1 o2 pq hp.le
    (by dsimp [q]; omega)
  have rm : RightMark C (W.drop (p+u.length)) (W.drop (q+u.length)) :=
    ⟨e, M, _, _, heRoot, hSep, hR₁, hR₂⟩
  let K := seg W Pre.length (w+v.length)
  have hwe : Pre.length ≤ w+v.length := by omega
  have limit : w+v.length+Y.length ≤ Pre.length+N*Y.length := by omega
  have hs := shift hW le_rfl hwe limit
  rw [he] at hs
  have cut₁ : v = seg W w Pre.length ++ K := by
    rw [join W hpre hwe, seg_occ ow]
  have cut₂ : u = seg W p (Pre.length+Y.length) ++ K := by
    dsimp [K]; rw [hs, join W hpv (by omega), seg_occ o0]
  have long : (C.τ+1)*a.length ≤ K.length := by
    dsimp [K, seg]; rw [win_length (by have := ow.end_le; omega)]; omega
  have fk : FracPower a K := S71.fracPower_infix hf
    ⟨seg W p (Pre.length+Y.length), [], by simpa using cut₂.symm⟩
  have cfgσ : D.Cfg σ := ⟨hc.common.nodup, fun c h => hc.common.consecutive.subset (hc.common.sub c h)⟩
  rw [← et]
  exact combine hD sw sp sq cfgσ m0 m1
    (fun s s' => self_shift hC H o0 o1 lm rm s s')
    (fun s s' => left_shift hC H hS hW sw sp ow o0 o0 o1 hwe (by omega) he cut₁ cut₂ ha fk long rm s s')
    (fun s s' => right_shift hC H hS hW sp sq o0 o1 o1 o2 hp.le (by dsimp [q]; omega) lm s s') hz

theorem leftTermAtAll {m n τ : ℕ} (hτ : 2 ≤ τ) (hτn : τ ≤ n) : LeftTermAtAll m n τ :=
  fun _ s => leftTermAt s.val (RankR.hyps s.val (by omega) hτ hτn).1

theorem lemmaFAt_of_signed {m n τ : ℕ} (hτ : 2 ≤ τ) (hn : 36*τ+17 ≤ n)
    (hs : SignedAtAll m n τ) : LemmaFAt m n τ :=
  lemmaFAt_of hτ hn hs (leftTermAtAll hτ (by omega))

end BurnsideOdd.LemF12X
