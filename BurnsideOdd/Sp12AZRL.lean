import BurnsideOdd.Sp12AZGen
import BurnsideOdd.Sp12AOS3

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U Sp12C Sp12D
  Sp12E Sp12P Sp12W Sp12AG

theorem seamUpper_len {m n r : ℕ} {d : Sp12P.Window m n r} (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (hw63 : n * a.length < w.length + 63 * a.length) :
    13 * a.length ≤ x.length ∧ 13 * a.length ≤ y.length := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, eZ, -, -, -, -, -, ha, hfw, -, hw, hQ, -, lx, ly, -, hsh, -⟩ := seam
  have hal := (ax.root_primitive a ha).length_pos
  have fQ : FracPower a Q := S47.frac_sub hfw ⟨x, y, hw.symm⟩
  have hQl : Q.length < 4 * 12 * a.length := hQ a ha Q (List.infix_refl _) fQ
  have hwl : w.length = x.length + Q.length + y.length := by
    rw [hw, List.length_append, List.length_append]
  have qw : ((n * a.length : ℕ) : ℚ) < (w.length : ℚ) + 63 * a.length := by exact_mod_cast hw63
  have qQ : (Q.length : ℚ) < 48 * a.length := by exact_mod_cast (by omega : Q.length < 48 * a.length)
  have qwl : (w.length : ℚ) = x.length + Q.length + y.length := by exact_mod_cast hwl
  have h449 : (449 : ℚ) * a.length ≤ (n : ℚ) * a.length :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
  have a0 : (0 : ℚ) < a.length := by exact_mod_cast hal
  push_cast at lx ly qw
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have h' : (x.length : ℚ) < 13 * a.length := by exact_mod_cast h
    nlinarith
  · by_contra h
    push Not at h
    have h' : (y.length : ℚ) < 13 * a.length := by exact_mod_cast h
    nlinarith

section Window

variable {m n r : ℕ}

theorem leftReadA_remL (d : Sp12P.Window m n r) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : PrepSlot d.T d.A d.B d.left d.middle d.right d.V d.a₀ d.a₁ d.gap d.L d.R d.kr d.mm
      d.X d.l₀ d.mid d.r₀ d.s₀ d.s₃ d.pp d.qq d.S₀ d.S₁ P w S a v W₁ W₂ W₃ W₄)
    (vl : VisL d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.s₀ d.pp d.qq d.S₀)
    (mf : MidFull d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid W₁ W₂ W₃ W₄ d.s₀ d.pp d.qq d.S₀)
    (sh : ShapeA (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB4 (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄)
    (rm : RemL (ctxR d.T) w a W₄) (h4 : W₄ ≠ []) : LeftReadA d ∧ d.l₀.length < d.qq := by
  have slot' := slot
  obtain ⟨-, -, -, ⟨A₀, B₀, x, t, y, u, Y, Q, seam⟩, -⟩ := slot'
  have pq := d.stretch.1.2.2.1
  obtain ⟨m1, m2, -⟩ := mf
  obtain ⟨-, lq, -⟩ := oneL4_arith (w1 := W₁.length) (w2 := W₂.length) (w3 := W₃.length) pq vl m1 m2
  have h24 := rm h4
  change n * a.length < w.length + 2 * 12 * a.length at h24
  obtain ⟨lgx, -⟩ := seamUpper_len hn seam (by omega)
  exact ⟨leftReadA_of_shape hn seam lgx sh, lq⟩

theorem leftProtR (d : Sp12P.Window m n r) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : PrepSlot d.T d.A d.B d.left d.middle d.right d.V d.a₀ d.a₁ d.gap d.L d.R d.kr d.mm
      d.X d.l₀ d.mid d.r₀ d.s₀ d.s₃ d.pp d.qq d.S₀ d.S₁ P w S a v W₁ W₂ W₃ W₄)
    (gd : Guards d.T d.dec d.left d.middle d.right d.V d.L d.X d.s₀ d.s₃ d.pp d.qq)
    (rm : RemL (ctxR d.T) w a W₄)
    (vm : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀ ∨
      MidFull d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid W₁ W₂ W₃ W₄ d.s₀ d.pp d.qq d.S₀)
    (sh : ShapeA (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB4 (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄)
    (anc : d.q ≤ d.c) (vl : VisL d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.s₀ d.pp d.qq d.S₀)
    (ppl : d.pp < d.l₀.length) :
    LeftReadA d ∧ S47.Short (ctxR d.T) 14 (seg d.A d.pp d.l₀.length) := by
  have k1e : d.k₁ = max d.pp (min d.l₀.length d.qq) := rfl
  have key : LeftReadA d ∧ d.l₀.length < d.qq ∧ d.k₁ ≤ d.far := by
    by_cases av : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀
    · obtain ⟨A₀, B₀, x, t, y, u, Y, Q, seam⟩ := slot.2.2.2.1
      have lgx := (Sp12Q.seam_longUpper d hn seam av).1
      exact ⟨leftReadA_of_shape hn seam lgx sh, l0_lt_qq d av, Window.k1_le_far d (Or.inl av)⟩
    · have nvr : ¬ VisR d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀ :=
        fun hr => av ⟨vl, hr⟩
      have mf := vm.resolve_left av
      have kf := Window.k1_le_far d (Or.inr ⟨W₁, W₂, W₃, W₄, mf⟩)
      by_cases hs : d.s₃ < d.ev
      · obtain ⟨lr, lq⟩ := leftReadA_one d odd hn slot gd hs vl nvr mf sh
        exact ⟨lr, lq, kf⟩
      by_cases h4 : W₄ = []
      · obtain ⟨lr, lq⟩ := leftReadA_w4 d odd hn slot vl mf sh h4
        exact ⟨lr, lq, kf⟩
      · obtain ⟨lr, lq⟩ := leftReadA_remL d odd hn slot vl mf sh rm h4
        exact ⟨lr, lq, kf⟩
  obtain ⟨lr, lq, kf⟩ := key
  refine ⟨lr, ?_⟩
  have near : d.near = d.pp := by
    dsimp only [Sp12P.Window.near]; rw [max_eq_right anc]; omega
  have live : d.near < d.far := by omega
  have rs := d.raw_short hn live
  rw [near] at rs
  have inst := d.fw.1.1
  have anc' := d.fw.2.2.2.2.2.1
  have lz : d.l₀ <+: d.X := ⟨_,by rw [anc'.1,List.append_assoc]⟩
  have la : d.l₀ <+: d.A := anc'.2.1.trans inst.2.2.1
  have sTop : S47.Short (ctxR d.T) 14 (seg d.X d.pp d.l₀.length) := rs.infix (seg_sub _ le_rfl (by omega))
  rwa [common_seg lz la le_rfl] at sTop

end Window

def AnchCrossLR (m n : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 12 (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    Sp12AO.GuardsS s.val (s.val.dec (k+1+1)) A'' E B'' V L X L₀ s₀ s₃ pp qq →
    RemL (ctxR s.val) w a W₄ →
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ ∨
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + 12 * V.length) →
    (ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
      MidFull s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀) →
    (ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
        ShapeB3 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
        ShapeB4 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) →
    AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
    VisL s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ s₀ pp qq S₀ →
    0 < armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ →
    ∀ Pg ug Sg Sg' : Wd m, Turned s.val (tieCR s.val) X Pg ug Sg → Pg.length+ug.length ≤ pp →
      S47.Short (ctxR s.val) 12 (seg X (Pg.length+ug.length) pp) →
      (ctxR s.val).LongOcc 63 A Pg ug Sg' →
      ∀ p₀ : ℕ, pp ≤ p₀ → p₀+(w0 a₀ a₁ mm).length ≤ min qq L₀.length →
        seg X p₀ (p₀+(w0 a₀ a₁ mm).length) = w0 a₀ a₁ mm →
      ∀ q, succOf Pg.length (TState.ofWord (ctxR s.val) 63 A).labels = some q →
        q < p₀+(w0 a₀ a₁ mm).length →
        Keep (ctxR s.val) A Pg.length q ∨
          Corners ((TState.ofWord (ctxR s.val) 63 A).sys (ctxR s.val)) Pg.length q 88 25

def AnchCrossL2R (m n : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 12 (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    Sp12AO.GuardsS s.val (s.val.dec (k+1+1)) A'' E B'' V L X L₀ s₀ s₃ pp qq →
    RemL (ctxR s.val) w a W₄ →
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ ∨
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + 12 * V.length) →
    (ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
      MidFull s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀) →
    (ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
        ShapeB3 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
        ShapeB4 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) →
    AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
    VisL s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ s₀ pp qq S₀ →
    0 < armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ →
    ∀ Pg ug Sg Sg' : Wd m, Turned s.val (tieCR s.val) X Pg ug Sg → Pg.length+ug.length ≤ pp →
      S47.Short (ctxR s.val) 12 (seg X (Pg.length+ug.length) pp) →
      (ctxR s.val).LongOcc 63 A Pg ug Sg' →
      ∀ p₀ : ℕ, pp ≤ p₀ → p₀+(w0 a₀ a₁ mm).length ≤ min qq L₀.length →
        seg X p₀ (p₀+(w0 a₀ a₁ mm).length) = w0 a₀ a₁ mm →
      ∀ q, succOf Pg.length (TState.ofWord (ctxR s.val) 63 A).labels = some q →
        q < p₀+(w0 a₀ a₁ mm).length →
      ∀ hq : Wd m, OccAt (ctxR s.val) 63 A q hq → WinLow.cut1 L₀ pp qq < q+hq.length →
        Keep (ctxR s.val) A Pg.length q ∨ LeftCorners s.val A Pg.length q

theorem anchCrossL2R_proved {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) : AnchCrossL2R m n := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot gd rm fl vm sh anc vl pos Pg ug Sg Sg' tr bf sd og p₀ lo hi sp q succ qlt hv ov cross
  let d : Sp12P.Window m n k := ⟨s,A,B,A'',E,B'',V,a₀,a₁,G,L,R,X,L₀,M,R₀,S₀,S₁,kr,mm,s₀,s₃,
    pp,qq,slot.1.1,slot.2.1⟩
  have eqq : d.qq = qq := rfl
  have epp : d.pp = pp := rfl
  have elen : d.l₀.length = L₀.length := rfl
  have ewl : d.w.length = (w0 a₀ a₁ mm).length := rfl
  have wp := Window.w_pos d hn
  have ppl : d.pp < d.l₀.length := by omega
  obtain ⟨⟨D, tail, hA, sD, nr⟩, shTop⟩ := leftProtR d odd hn slot gd.1 rm vm sh anc vl ppl
  have inst := d.fw.1.1
  have K := ctxR_std d.T (by decide) (by omega)
  obtain ⟨HA,-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn inst.1
  have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax HA) succ
  have anc' := d.fw.2.2.2.2.2.1
  have lz : d.l₀ <+: d.X := ⟨_,by rw [anc'.1,List.append_assoc]⟩
  have la : d.l₀ <+: d.A := anc'.2.1.trans inst.2.2.1
  have Al := la.length_le
  have sd' : S47.Short (ctxR d.T) 12 (seg d.A (Pg.length+ug.length) pp) := by
    rw [← common_seg lz la (by omega)]; exact sd
  have sh26 : S47.Short (ctxR d.T) 26 (seg d.A (Pg.length+ug.length) d.l₀.length) := by
    rw [← seg_append d.A bf (by omega) Al]
    exact sd'.append shTop
  have qL : q < d.l₀.length := by omega
  have gL : Pg.length + ug.length ≤ d.l₀.length := by omega
  have off := offC_of d.T hn HA ⟨Pg,Sg',og,rfl⟩ lt hA qL gL sh26 sD nr
  have ret : ∀ hq, OccAt (ctxR d.T) 63 d.A q hq → ∀ b ∈ (ctxR d.T).Root, FracPower b hq →
      q + hq.length - max q pp < 63 * b.length := fun hq' ov' b hb fb =>
    retained_len d.T hn ov' hb fb hA qL ppl.le shTop sD nr
  have spl := Window.guardSpell_left d odd hn gd pos tr bf sd og
  exact Or.inr ⟨off, onC_of_spell d.T hn HA succ spl off ret⟩

theorem anchCrossLR_of {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) (h2 : AnchCrossL2R m n) :
    AnchCrossLR m n := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot gd rm fl vm sh anc vl pos Pg ug Sg Sg' tr bf sd og p₀ lo hi sp q succ qlt
  let d : Sp12P.Window m n k := ⟨s,A,B,A'',E,B'',V,a₀,a₁,G,L,R,X,L₀,M,R₀,S₀,S₁,kr,mm,s₀,s₃,
    pp,qq,slot.1.1,slot.2.1⟩
  have eqq : d.qq = qq := rfl
  have epp : d.pp = pp := rfl
  have ewl : d.w.length = (w0 a₀ a₁ mm).length := rfl
  have elen : d.l₀.length = L₀.length := rfl
  have eXl : d.X.length = X.length := rfl
  have em : d.mid.length = M.length := rfl
  have er : d.r₀.length = R₀.length := rfl
  have ek1 : d.k₁ = WinLow.cut1 L₀ pp qq := rfl
  have ek2 : d.k₂ = WinLow.cut2 L₀ M pp qq := rfl
  have c1e : WinLow.cut1 L₀ pp qq = max pp (min L₀.length qq) := rfl
  have c2e : WinLow.cut2 L₀ M pp qq = max (max pp (min L₀.length qq)) (min (L₀.length+M.length) qq) := rfl
  have inst := d.fw.1.1
  have K := ctxR_std d.T (by decide) (by omega)
  obtain ⟨HA,-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn inst.1
  obtain ⟨hv,ov⟩ := OccAt.of_label K.ax HA (succOf_mem _ succ)
  by_cases cross : WinLow.cut1 L₀ pp qq < q+hv.length
  · rcases h2 k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ slot gd rm fl vm sh anc vl pos Pg ug Sg Sg' tr bf sd og p₀ lo hi sp q succ qlt hv ov cross
      with kp|lc
    · exact Or.inl kp
    · exact Or.inr (corners_of_left d.T hn HA succ lc)
  · exfalso
    have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax HA) succ
    have kf := Window.k1_le_far d (vm.imp id (fun h => ⟨W₁,W₂,W₃,W₄,h⟩))
    have wp := Window.w_pos d hn
    have anc' := d.fw.2.2.2.2.2.1
    have lz : d.l₀ <+: d.X := ⟨_,by rw [anc'.1,List.append_assoc]⟩
    have la : d.l₀ <+: d.A := anc'.2.1.trans inst.2.2.1
    have pq := d.stretch.1.2.2.1
    have qe := d.stretch.1.2.2.2.1
    have near : d.near=d.pp := by
      dsimp only [Sp12P.Window.near];rw [max_eq_right (show d.q ≤ d.c from anc)];omega
    change d.k₁ ≤ d.far at kf
    have k1e : d.k₁ = min L₀.length qq := by
      simp only [Sp12P.Window.k₁, WinLow.cut1]; change max pp (min L₀.length qq) = _; omega
    have live : d.near < d.far := by rw [near]; change pp < _; omega
    have rs := d.raw_short hn live
    rw [near] at rs
    have shTop : S47.Short (ctxR d.T) 14 (seg d.X d.pp d.k₁) := rs.infix (seg_sub _ le_rfl kf)
    have Xl : L₀.length ≤ X.length := lz.length_le
    have sh26 : S47.Short (ctxR d.T) 26 (seg X (Pg.length+ug.length) d.k₁) := by
      rw [← seg_append X bf (by change pp ≤ _; omega) (by omega)]
      exact sd.append shTop
    rw [common_seg lz la (by omega)] at sh26
    have eAl : d.A.length = A.length := rfl
    exact too_short d.T hn og ov lt sh26 (by omega) (by have := la.length_le; omega)

theorem leftZeroX_R {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) : LeftZeroX m n (ExR m n) := by
  have cL := anchCrossLR_of odd hn (anchCrossL2R_proved (m := m) odd hn)
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot ex fl vm sh anc vl
  let d : Sp12P.Window m n k := ⟨s,A,B,A'',E,B'',V,a₀,a₁,G,L,R,X,L₀,M,R₀,S₀,S₁,kr,mm,s₀,s₃,
    pp,qq,slot.1.1,slot.2.1⟩
  by_contra ne
  have hl : 0 < d.nl := Nat.pos_of_ne_zero ne
  obtain ⟨p₀,lo,hi,sp⟩ := d.left_span hn (K:=0) hl
  have wp := Sp12AZ.Window.w_pos d hn
  have len0 := length_pat d.Y d.w 0
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-137+88≤n;linarith) d.fw.2.2.2.2.1
  obtain ⟨lbl, b, hlab, hb, hp⟩ := ex.1.1.2 (by change d.pp < d.l₀.length; omega) (by change d.pp < d.qq; omega)
  obtain ⟨Pg, ug, Sg, tr, bf, hpX, side, hSg, edit⟩ := Sp12AO.leftSp_edit d.T hn H hlab hb hp
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have sd : S47.Short (ctxR d.T) 12 (seg d.X (Pg.length+ug.length) d.pp) :=
    FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl (Or.inr ⟨_,side,List.infix_refl _⟩)
  apply Sp12AO.Window.left_zeroS d odd hn anc hl tr bf sd
  intro Sg' og
  exact Sp12AO.Window.left_dataS d odd hn hl (S := Sg) og
    (Sp12AO.Window.left_one d odd hn hl tr bf (fun p₀ lo' _ _ =>
      Sp12AO.spell_of_edit ax rfl edit hpX (Nat.sub_le_sub_right lo' _)))
    (cL k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
        W₁ W₂ W₃ W₄ slot ex.1.1 ex.2 fl vm sh anc vl hl Pg ug Sg Sg' tr bf sd og) bf

theorem rightZeroX_S2 {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) (cR : Sp12AO.AnchCrossRS2 m n) :
    RightZeroX m n (ExS2 m n) := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot gs fl vm sh anc vr
  let d : Sp12P.Window m n k := ⟨s,A,B,A'',E,B'',V,a₀,a₁,G,L,R,X,L₀,M,R₀,S₀,S₁,kr,mm,s₀,s₃,
    pp,qq,slot.1.1,slot.2.1⟩
  have gd := gs.1.1
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-137+88≤n;linarith) d.fw.2.2.2.2.1
  by_contra ne
  have hr : 0 < d.nr := Nat.pos_of_ne_zero ne
  obtain ⟨p₁,lo₁,hi₁,sp₁⟩ := d.right_span hn (K:=0) hr
  have wp := Sp12AZ.Window.w_pos d hn
  have len0 := length_pat d.Y d.w 0
  have pq := d.stretch.1.2.2.1
  have qe := d.stretch.1.2.2.2.1
  have eqq0 : d.qq = qq := rfl
  have epp0 : d.pp = pp := rfl
  have eL00 : d.l₀.length = L₀.length := rfl
  have eM0 : d.mid.length = M.length := rfl
  rcases gs.2 with ⟨Pg, ug, Sg, tr, side, hpos, spellR⟩ | empty | early
  · have bfP : d.pp < Pg.length := Sp12AO.Window.right_guardS d hn hr hpos
    obtain ⟨after, sdb⟩ := side bfP
    obtain ⟨e, A', a', vv, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', he, ha', hv, T2, hD⟩ := spellR bfP
    have hD' : D₁ = seg X qq Pg.length := by
      rcases hD with h | h
      · exact h
      · exfalso; omega
    have hX := tr.1.1
    have Xlen := congrArg List.length hX
    simp only [List.length_append] at Xlen
    have eqq : d.qq = qq := rfl
    have epp : d.pp = pp := rfl
    have eXl : d.X.length = X.length := rfl
    have eL0 : d.l₀.length = L₀.length := rfl
    have eM : d.mid.length = M.length := rfl
    have er0 : d.r₀.length = R₀.length := rfl
    obtain ⟨-, hM, b₁, hb₁, hfb₁, hθ⟩ := tr.1
    have e1 : a'.length = b₁.length := ax.root_length_eq hb₁ ha' hfb₁ (IsCompl.fracPower hv)
      (by rw [ctxR_τ]; omega)
    have hsemi := H.semi' Pg ug Sg b₁ hX hM hb₁ hfb₁ hθ
    rw [ctxR_S, ctxR_τ] at hsemi
    have hk : ((ctxR d.T).τ + 1) * a'.length ≤ ug.length := by rw [ctxR_τ, e1]; omega
    have hbd : ug.length + (2 * (ctxR d.T).S + (ctxR d.T).τ + 1) * a'.length ≤ (ctxR d.T).n * a'.length := by
      rw [ctxR_S, ctxR_τ, e1]
      omega
    have sc := d.fw.2.2.2.2.1
    have tr' : Turned d.T (tieCR d.T) (d.inv d.X) (d.inv Sg) (d.inv ug) (d.inv Pg) :=
      ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv d.T (by decide) (by omega) H tr.1).mp tr.2⟩
    let N := d.X.length
    have hN : N = d.X.length := rfl
    have endS : (d.inv Sg).length+(d.inv ug).length=N-Pg.length := by
      simp only [Sp12P.Window.inv,winv_length];dsimp [N];omega
    have bf' : (d.inv Sg).length+(d.inv ug).length ≤ d.X.length-d.qq := by rw [endS];omega
    have sd' : S47.Short (ctxR d.T) 12 (seg (d.inv d.X) ((d.inv Sg).length+(d.inv ug).length) (d.X.length-d.qq)) := by
      rw [endS,d.flipped_seg after (by omega)]
      exact LayLarge.short_winv d.T ax (FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl sdb)
    apply Sp12AO.Window.right_zeroS d odd hn anc hr tr bfP side
    intro Sg' og
    exact Sp12AO.Window.right_dataS d odd hn hr og
      (Sp12AO.Window.right_one2 d odd hn hr tr' bf' (fun p₀ lo' hi' _ => by
        rw [endS]
        exact Sp12AO.spell2_of_right ax (RankR.ctxR_can_winv d.T) (RankR.ctxR_tri_winv d.T) hX ha' hv T2
          hD' (by omega) after hk hbd (by omega) (by omega)))
      (cR k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
        W₁ W₂ W₃ W₄ slot gs fl vm sh anc vr hr _ _ _ Sg' tr' bf' sd' og) bf'
  · exfalso; omega
  · exfalso; omega

theorem burnside_infinite_odd_449_of_R {m n : ℕ} (hm : 2 ≤ m) (odd : n % 2 = 1) (hn : 449 ≤ n)
    (cR : Sp12AO.AnchCrossRS2 m n) : Infinite (Burnside m n) :=
  burnside_infinite_odd_449_of_X hm odd hn (supplyX_R odd hn) toGuards_R (leftZeroX_R odd hn)
    (rightZeroX_mono impX_R_S2 (rightZeroX_S2 odd hn cR))

theorem burnside_infinite_odd_449_R {m n : ℕ} (hm : 2 ≤ m) (odd : n % 2 = 1) (hn : 449 ≤ n) :
    Infinite (Burnside m n) :=
  burnside_infinite_odd_449_of_R hm odd hn
    (Sp12AO.anchCrossRS2_of odd hn (Sp12AO.anchCrossR2S2_of odd hn (Sp12AO.anchCrossR3S2_of odd hn
      (Sp12AO.onCrossRS2_of odd hn (Sp12AO.guardSpellRS2_proved odd hn)))))

end BurnsideOdd.Sp12AZ
