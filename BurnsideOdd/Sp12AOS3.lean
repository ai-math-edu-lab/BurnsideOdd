import BurnsideOdd.Sp12AOBridge
import BurnsideOdd.Sp12AORight
import BurnsideOdd.Sp12AOLeft
import BurnsideOdd.Sp12AZBridge
import BurnsideOdd.Sp12AZOnX

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AO

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U Sp12C Sp12D
  Sp12E Sp12P Sp12W Sp12AG Sp12AZ

def AnchCrossRS2 (m n : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 12 (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    GuardsS2 s.val (s.val.dec (k+1+1)) A'' E B'' V L X L₀ M s₀ s₃ pp qq →
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ ∨
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + 12 * V.length) →
    (ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
      MidFull s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀) →
    ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ →
    AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
    VisR s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ →
    0 < armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ →
    ∀ Pg ug Sg Sg' : Wd m, Turned s.val (tieCR s.val) (winv (ctxR s.val).inv X) Pg ug Sg →
      Pg.length+ug.length ≤ X.length-qq →
      S47.Short (ctxR s.val) 12 (seg (winv (ctxR s.val).inv X) (Pg.length+ug.length) (X.length-qq)) →
      (ctxR s.val).LongOcc 63 (winv (ctxR s.val).inv B) Pg ug Sg' →
      ∀ p₀ : ℕ, X.length-qq ≤ p₀ → p₀+(w0 a₀ a₁ mm).length ≤ R₀.length →
        seg (winv (ctxR s.val).inv X) p₀ (p₀+(w0 a₀ a₁ mm).length) = winv (ctxR s.val).inv (w0 a₀ a₁ mm) →
      ∀ q, succOf Pg.length (TState.ofWord (ctxR s.val) 63 (winv (ctxR s.val).inv B)).labels = some q →
        q < p₀+(w0 a₀ a₁ mm).length →
        Keep (ctxR s.val) (winv (ctxR s.val).inv B) Pg.length q ∨
          Corners ((TState.ofWord (ctxR s.val) 63 (winv (ctxR s.val).inv B)).sys (ctxR s.val)) Pg.length q 88 25

def AnchCrossR2S2 (m n : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 12 (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    GuardsS2 s.val (s.val.dec (k+1+1)) A'' E B'' V L X L₀ M s₀ s₃ pp qq →
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ ∨
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + 12 * V.length) →
    (ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
      MidFull s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀) →
    ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ →
    AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
    VisR s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ →
    0 < armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ →
    ∀ Pg ug Sg Sg' : Wd m, Turned s.val (tieCR s.val) (winv (ctxR s.val).inv X) Pg ug Sg →
      Pg.length+ug.length ≤ X.length-qq →
      S47.Short (ctxR s.val) 12 (seg (winv (ctxR s.val).inv X) (Pg.length+ug.length) (X.length-qq)) →
      (ctxR s.val).LongOcc 63 (winv (ctxR s.val).inv B) Pg ug Sg' →
      ∀ p₀ : ℕ, X.length-qq ≤ p₀ → p₀+(w0 a₀ a₁ mm).length ≤ R₀.length →
        seg (winv (ctxR s.val).inv X) p₀ (p₀+(w0 a₀ a₁ mm).length) = winv (ctxR s.val).inv (w0 a₀ a₁ mm) →
      ∀ q, succOf Pg.length (TState.ofWord (ctxR s.val) 63 (winv (ctxR s.val).inv B)).labels = some q →
        q < p₀+(w0 a₀ a₁ mm).length →
      ∀ hq : Wd m, OccAt (ctxR s.val) 63 (winv (ctxR s.val).inv B) q hq →
        min (X.length-WinLow.cut2 L₀ M pp qq) R₀.length < q+hq.length →
        Keep (ctxR s.val) (winv (ctxR s.val).inv B) Pg.length q ∨
          LeftCorners s.val (winv (ctxR s.val).inv B) Pg.length q

def AnchCrossR3S2 (m n : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 12 (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    GuardsS2 s.val (s.val.dec (k+1+1)) A'' E B'' V L X L₀ M s₀ s₃ pp qq →
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ ∨
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + 12 * V.length) →
    (ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
      MidFull s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀) →
    ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ →
    AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
    VisR s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ →
    0 < armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ →
    ∀ Pg ug Sg Sg' : Wd m, Turned s.val (tieCR s.val) (winv (ctxR s.val).inv X) Pg ug Sg →
      Pg.length+ug.length ≤ X.length-qq →
      S47.Short (ctxR s.val) 12 (seg (winv (ctxR s.val).inv X) (Pg.length+ug.length) (X.length-qq)) →
      (ctxR s.val).LongOcc 63 (winv (ctxR s.val).inv B) Pg ug Sg' →
      ∀ p₀ : ℕ, X.length-qq ≤ p₀ → p₀+(w0 a₀ a₁ mm).length ≤ R₀.length →
        seg (winv (ctxR s.val).inv X) p₀ (p₀+(w0 a₀ a₁ mm).length) = winv (ctxR s.val).inv (w0 a₀ a₁ mm) →
      ∀ q, succOf Pg.length (TState.ofWord (ctxR s.val) 63 (winv (ctxR s.val).inv B)).labels = some q →
        q < p₀+(w0 a₀ a₁ mm).length →
      ∀ hq : Wd m, OccAt (ctxR s.val) 63 (winv (ctxR s.val).inv B) q hq →
        min (X.length-WinLow.cut2 L₀ M pp qq) R₀.length < q+hq.length →
        Keep (ctxR s.val) (winv (ctxR s.val).inv B) Pg.length q ∨
          (OnC s.val (winv (ctxR s.val).inv B) Pg.length q ∧
            (¬ ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ →
              OffC s.val (winv (ctxR s.val).inv B) q))

def OnCrossRS2 (m n : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 12 (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    GuardsS2 s.val (s.val.dec (k+1+1)) A'' E B'' V L X L₀ M s₀ s₃ pp qq →
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ ∨
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + 12 * V.length) →
    (ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
      MidFull s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀) →
    ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ →
    AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
    VisR s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ →
    0 < armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ →
    ∀ Pg ug Sg Sg' : Wd m, Turned s.val (tieCR s.val) (winv (ctxR s.val).inv X) Pg ug Sg →
      Pg.length+ug.length ≤ X.length-qq →
      S47.Short (ctxR s.val) 12 (seg (winv (ctxR s.val).inv X) (Pg.length+ug.length) (X.length-qq)) →
      (ctxR s.val).LongOcc 63 (winv (ctxR s.val).inv B) Pg ug Sg' →
      ∀ p₀ : ℕ, X.length-qq ≤ p₀ → p₀+(w0 a₀ a₁ mm).length ≤ R₀.length →
        seg (winv (ctxR s.val).inv X) p₀ (p₀+(w0 a₀ a₁ mm).length) = winv (ctxR s.val).inv (w0 a₀ a₁ mm) →
      ∀ q, succOf Pg.length (TState.ofWord (ctxR s.val) 63 (winv (ctxR s.val).inv B)).labels = some q →
        q < p₀+(w0 a₀ a₁ mm).length →
      ∀ hq : Wd m, OccAt (ctxR s.val) 63 (winv (ctxR s.val).inv B) q hq →
        min (X.length-WinLow.cut2 L₀ M pp qq) R₀.length < q+hq.length →
        Keep (ctxR s.val) (winv (ctxR s.val).inv B) Pg.length q ∨
          OnC s.val (winv (ctxR s.val).inv B) Pg.length q

def GuardSpellRS2 (m n : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 12 (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    GuardsS2 s.val (s.val.dec (k+1+1)) A'' E B'' V L X L₀ M s₀ s₃ pp qq →
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ ∨
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + 12 * V.length) →
    (ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
      MidFull s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀) →
    ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ →
    AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
    VisR s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ →
    0 < armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ →
    ∀ Pg ug Sg Sg' : Wd m, Turned s.val (tieCR s.val) (winv (ctxR s.val).inv X) Pg ug Sg →
      Pg.length+ug.length ≤ X.length-qq →
      S47.Short (ctxR s.val) 12 (seg (winv (ctxR s.val).inv X) (Pg.length+ug.length) (X.length-qq)) →
      (ctxR s.val).LongOcc 63 (winv (ctxR s.val).inv B) Pg ug Sg' →
      ∀ p₀ : ℕ, X.length-qq ≤ p₀ → p₀+(w0 a₀ a₁ mm).length ≤ R₀.length →
        seg (winv (ctxR s.val).inv X) p₀ (p₀+(w0 a₀ a₁ mm).length) = winv (ctxR s.val).inv (w0 a₀ a₁ mm) →
      ∀ q, succOf Pg.length (TState.ofWord (ctxR s.val) 63 (winv (ctxR s.val).inv B)).labels = some q →
        q < p₀+(w0 a₀ a₁ mm).length →
      ∀ hq : Wd m, OccAt (ctxR s.val) 63 (winv (ctxR s.val).inv B) q hq →
        min (X.length-WinLow.cut2 L₀ M pp qq) R₀.length < q+hq.length →
        GuardSpell s.val (winv (ctxR s.val).inv B) Pg.length (X.length - qq)

theorem onCrossRS2_of {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) (hsp : GuardSpellRS2 m n) :
    OnCrossRS2 m n := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot gd fl vm sh anc vr pos Pg ug Sg Sg' tr bf sd og p₀ lo hi sp q succ qlt hv ov cross
  right
  have spl := hsp k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot gd fl vm sh anc vr pos Pg ug Sg Sg' tr bf sd og p₀ lo hi sp q succ qlt hv ov cross
  let d : Sp12P.Window m n k := ⟨s,A,B,A'',E,B'',V,a₀,a₁,G,L,R,X,L₀,M,R₀,S₀,S₁,kr,mm,s₀,s₃,
    pp,qq,slot.1.1,slot.2.1⟩
  have eqq : d.qq = qq := rfl
  have elen : d.l₀.length = L₀.length := rfl
  have eXl : d.X.length = X.length := rfl
  have em : d.mid.length = M.length := rfl
  have er : d.r₀.length = R₀.length := rfl
  obtain ⟨⟨F, tail, hB, sF, nr⟩, lmq, shTop⟩ := rightProt d odd hn slot vm sh anc vr
  have inst := d.fw.1.1
  have K := ctxR_std d.T (by decide) (by omega)
  obtain ⟨HA, -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn
    (inverse_can d.stage.property.1 odd hn inst.2.1)
  have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax HA) succ
  have anc' := d.fw.2.2.2.2.2.1
  have hZ := anc'.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  obtain ⟨g',hg'⟩ := anc'.2.2.1.trans inst.2.2.2.1
  have la : d.inv d.r₀ <+: d.inv d.B := ⟨d.inv g',by rw [←hg'];exact (winv_append ..).symm⟩
  have rl : (d.inv d.r₀).length = R₀.length := winv_length ..
  have Bl := la.length_le
  rw [rl] at Bl
  have kr2 : X.length - qq ≤ R₀.length := by omega
  have sd' : S47.Short (ctxR d.T) 12 (seg (d.inv d.B) (Pg.length+ug.length) (X.length-qq)) := by
    rw [← common_seg lz la (by rw [rl]; exact kr2)]; exact sd
  have sh26 : S47.Short (ctxR d.T) 26 (seg (d.inv d.B) (Pg.length+ug.length) (d.inv d.r₀).length) := by
    rw [rl, ← seg_append (d.inv d.B) bf kr2 Bl]
    exact sd'.append shTop
  have qL : q < (d.inv d.r₀).length := by rw [rl]; omega
  have gL : Pg.length + ug.length ≤ (d.inv d.r₀).length := by rw [rl]; omega
  have off := offC_of d.T hn HA ⟨Pg,Sg',og,rfl⟩ lt hB qL gL sh26 sF nr
  have ret : ∀ hq, OccAt (ctxR d.T) 63 (d.inv d.B) q hq → ∀ b ∈ (ctxR d.T).Root, FracPower b hq →
      q + hq.length - max q (X.length - qq) < 63 * b.length := fun hq' ov' b hb fb =>
    retained_len d.T hn ov' hb fb hB qL (by rw [rl]; exact kr2) (by rw [rl]; exact shTop) sF nr
  exact onC_of_spell d.T hn HA succ spl off ret

theorem anchCrossR3S2_of {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) (h : OnCrossRS2 m n) :
    AnchCrossR3S2 m n := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot gd fl vm sh anc vr pos Pg ug Sg Sg' tr bf sd og p₀ lo hi sp q succ qlt hv ov cross
  rcases h k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ slot gd fl vm sh anc vr pos Pg ug Sg Sg' tr bf sd og p₀ lo hi sp q succ qlt hv ov cross
    with kp|onc
  · exact Or.inl kp
  refine Or.inr ⟨onc, fun nav => ?_⟩
  let d : Sp12P.Window m n k := ⟨s,A,B,A'',E,B'',V,a₀,a₁,G,L,R,X,L₀,M,R₀,S₀,S₁,kr,mm,s₀,s₃,
    pp,qq,slot.1.1,slot.2.1⟩
  have eqq : d.qq = qq := rfl
  have epp : d.pp = pp := rfl
  have ewl : d.w.length = (w0 a₀ a₁ mm).length := rfl
  have elen : d.l₀.length = L₀.length := rfl
  have eXl : d.X.length = X.length := rfl
  have em : d.mid.length = M.length := rfl
  have er : d.r₀.length = R₀.length := rfl
  have mf := vm.resolve_left nav
  have nvl : ¬ VisL s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ s₀ pp qq S₀ := fun hl => nav ⟨hl, vr⟩
  obtain ⟨⟨F,tail,hB,sF,nr⟩, nk, lmq⟩ := rightReadB_one d odd hn slot vr nvl mf anc sh
  have inst := d.fw.1.1
  have K := ctxR_std d.T (by decide) (by omega)
  have ax := K.ax
  obtain ⟨HA,-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn
    (inverse_can d.stage.property.1 odd hn inst.2.1)
  have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax HA) succ
  have pq := d.stretch.1.2.2.1
  have qe := d.stretch.1.2.2.2.1
  have far : d.far=d.qq := by
    dsimp only [Sp12P.Window.far];rw [min_eq_right (show d.b≤d.ev from anc)];dsimp [Sp12P.Window.b];omega
  have live : d.near < d.far := by rw [far]; omega
  have rs := d.raw_short hn live
  rw [far] at rs
  let N := X.length
  have anc' := d.fw.2.2.2.2.2.1
  have hZ := anc'.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  obtain ⟨g',hg'⟩ := anc'.2.2.1.trans inst.2.2.2.1
  have la : d.inv d.r₀ <+: d.inv d.B := ⟨d.inv g',by rw [←hg'];exact (winv_append ..).symm⟩
  have rl : (d.inv d.r₀).length=R₀.length := winv_length ..
  have ixl : (d.inv d.X).length = N := winv_length ..
  have wp := Window.w_pos d hn
  have kr1 : R₀.length ≤ N - d.near := by dsimp only [N]; omega
  have kr2 : N - qq ≤ R₀.length := by dsimp only [N]; omega
  have shTop : S47.Short (ctxR d.T) 14 (seg (d.inv d.X) (N-qq) R₀.length) := by
    have sTop : S47.Short (ctxR d.T) 14 (seg (d.inv d.X) (d.X.length-d.qq) (d.X.length-d.near)) := by
      rw [d.flipped_seg (show d.near ≤ d.qq by omega) qe]; exact LayLarge.short_winv d.T ax rs
    exact sTop.infix (seg_sub _ (by omega) (by omega))
  have sh26 : S47.Short (ctxR d.T) 26 (seg (d.inv d.X) (Pg.length+ug.length) R₀.length) := by
    rw [← seg_append (d.inv d.X) bf kr2 (by rw [ixl]; dsimp only [N]; omega)]
    exact sd.append shTop
  rw [common_seg lz la (by rw [rl])] at sh26
  rw [← rl] at sh26
  exact offC_of d.T hn HA ⟨Pg,Sg',og,rfl⟩ lt hB (by rw [rl]; omega) (by rw [rl]; omega) sh26 sF nr

theorem anchCrossR2S2_of {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) (h3 : AnchCrossR3S2 m n) :
    AnchCrossR2S2 m n := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot gd fl vm sh anc vr pos Pg ug Sg Sg' tr bf sd og p₀ lo hi sp q succ qlt hv ov cross
  rcases h3 k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ slot gd fl vm sh anc vr pos Pg ug Sg Sg' tr bf sd og p₀ lo hi sp q succ qlt hv ov cross
    with kp|⟨onc,offc⟩
  · exact Or.inl kp
  refine Or.inr ⟨?_, onc⟩
  by_cases av : ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀
  swap
  · exact offc av
  let d : Sp12P.Window m n k := ⟨s,A,B,A'',E,B'',V,a₀,a₁,G,L,R,X,L₀,M,R₀,S₀,S₁,kr,mm,s₀,s₃,
    pp,qq,slot.1.1,slot.2.1⟩
  have eqq : d.qq = qq := rfl
  have epp : d.pp = pp := rfl
  have ewl : d.w.length = (w0 a₀ a₁ mm).length := rfl
  have elen : d.l₀.length = L₀.length := rfl
  have eXl : d.X.length = X.length := rfl
  have em : d.mid.length = M.length := rfl
  have er : d.r₀.length = R₀.length := rfl
  have ek2 : d.k₂ = WinLow.cut2 L₀ M pp qq := rfl
  have c2e : WinLow.cut2 L₀ M pp qq = max (max pp (min L₀.length qq)) (min (L₀.length+M.length) qq) := rfl
  have inst := d.fw.1.1
  have K := ctxR_std d.T (by decide) (by omega)
  have ax := K.ax
  obtain ⟨HA,-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn
    (inverse_can d.stage.property.1 odd hn inst.2.1)
  obtain ⟨A₀,B₀,x,t,y,u',Y,Q,seam⟩ := slot.2.2.2.1
  have lgy := (Sp12Q.seam_longUpper d hn seam av).2
  obtain ⟨F,tail,hB,sF,nr⟩ := rightReadB_of_shapeA (d:=d) hn seam lgy sh
  have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax HA) succ
  have l0q := l0_lt_qq d av
  have ppl : pp < L₀.length := by
    have h1 := av.1
    simp only [cw, clamp, WinLow.cut1] at h1
    omega
  have nk := Window.near_lt_k2 d (Or.inl av)
  have pq := d.stretch.1.2.2.1
  have qe := d.stretch.1.2.2.2.1
  have far : d.far=d.qq := by
    dsimp only [Sp12P.Window.far];rw [min_eq_right (show d.b≤d.ev from anc)];dsimp [Sp12P.Window.b];omega
  have live : d.near < d.far := by
    rw [far]; have : d.k₂ ≤ qq := by rw [ek2, c2e]; omega
    omega
  have rs := d.raw_short hn live
  rw [far] at rs
  let N := X.length
  have anc' := d.fw.2.2.2.2.2.1
  have hZ := anc'.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  obtain ⟨g',hg'⟩ := anc'.2.2.1.trans inst.2.2.2.1
  have la : d.inv d.r₀ <+: d.inv d.B := ⟨d.inv g',by rw [←hg'];exact (winv_append ..).symm⟩
  have rl : (d.inv d.r₀).length=R₀.length := winv_length ..
  have ixl : (d.inv d.X).length = N := winv_length ..
  have nr0 := d.bounds.1
  have wp := Window.w_pos d hn
  have kr1 : R₀.length ≤ N - d.near := by
    have : d.k₂ ≤ L₀.length + M.length := by rw [ek2, c2e]; omega
    dsimp only [N]; omega
  have kr2 : N - qq ≤ R₀.length := by dsimp only [N]; omega
  have shTop : S47.Short (ctxR d.T) 14 (seg (d.inv d.X) (N-qq) R₀.length) := by
    have sTop : S47.Short (ctxR d.T) 14 (seg (d.inv d.X) (d.X.length-d.qq) (d.X.length-d.near)) := by
      rw [d.flipped_seg (show d.near ≤ d.qq by omega) qe]; exact LayLarge.short_winv d.T ax rs
    exact sTop.infix (seg_sub _ (by omega) (by omega))
  have sh26 : S47.Short (ctxR d.T) 26 (seg (d.inv d.X) (Pg.length+ug.length) R₀.length) := by
    rw [← seg_append (d.inv d.X) bf kr2 (by rw [ixl]; dsimp only [N]; omega)]
    exact sd.append shTop
  rw [common_seg lz la (by rw [rl])] at sh26
  rw [← rl] at sh26
  exact offC_of d.T hn HA ⟨Pg,Sg',og,rfl⟩ lt hB (by rw [rl]; omega) (by rw [rl]; omega) sh26 sF nr

theorem anchCrossRS2_of {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) (h2 : AnchCrossR2S2 m n) :
    AnchCrossRS2 m n := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot gd fl vm sh anc vr pos Pg ug Sg Sg' tr bf sd og p₀ lo hi sp q succ qlt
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
  have ax := K.ax
  obtain ⟨HA,-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn
    (inverse_can d.stage.property.1 odd hn inst.2.1)
  obtain ⟨hv,ov⟩ := OccAt.of_label K.ax HA (succOf_mem _ succ)
  by_cases cross : min (X.length-WinLow.cut2 L₀ M pp qq) R₀.length < q+hv.length
  · rcases h2 k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ slot gd fl vm sh anc vr pos Pg ug Sg Sg' tr bf sd og p₀ lo hi sp q succ qlt hv ov cross
      with kp|lc
    · exact Or.inl kp
    · exact Or.inr (corners_of_left d.T hn HA succ lc)
  · exfalso
    have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax HA) succ
    have wslot := slot.2.2.2.2.1
    have wl : W₁.length ≤ M.length := by rw [wslot]; simp only [List.length_append]; omega
    have nk := Window.near_lt_k2 d (vm.imp id (fun h => ⟨W₁,W₂,W₃,W₄,wl,h⟩))
    have pq := d.stretch.1.2.2.1
    have qe := d.stretch.1.2.2.2.1
    have far : d.far=d.qq := by
      dsimp only [Sp12P.Window.far];rw [min_eq_right (show d.b≤d.ev from anc)];dsimp [Sp12P.Window.b];omega
    have k2q : d.k₂ ≤ qq := by
      simp only [Sp12P.Window.k₂, WinLow.cut2, WinLow.cut1]; change max (max pp (min L₀.length qq)) (min (L₀.length+M.length) qq) ≤ qq; omega
    have live : d.near < d.far := by rw [far]; change _ < qq; omega
    have rs := d.raw_short hn live
    rw [far] at rs
    let N := X.length
    let KR := min (X.length-WinLow.cut2 L₀ M pp qq) R₀.length
    have anc' := d.fw.2.2.2.2.2.1
    have hZ := anc'.1
    have Xlen := congrArg List.length hZ
    simp only [List.length_append] at Xlen
    have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
    obtain ⟨g',hg'⟩ := anc'.2.2.1.trans inst.2.2.2.1
    have la : d.inv d.r₀ <+: d.inv d.B := ⟨d.inv g',by rw [←hg'];exact (winv_append ..).symm⟩
    have rl : (d.inv d.r₀).length=R₀.length := winv_length ..
    have ixl : (d.inv d.X).length = N := winv_length ..
    have nr := d.bounds.1
    have kr1 : KR ≤ N - d.near := by
      have : d.k₂ = WinLow.cut2 L₀ M pp qq := rfl
      dsimp only [KR, N]; omega
    have kr2 : N - qq ≤ KR := by
      have : d.k₂ = WinLow.cut2 L₀ M pp qq := rfl
      have := Window.w_pos d hn
      change 0 < (w0 a₀ a₁ mm).length at this
      dsimp only [KR, N]; omega
    have shTop : S47.Short (ctxR d.T) 14 (seg (d.inv d.X) (N-qq) KR) := by
      have sTop : S47.Short (ctxR d.T) 14 (seg (d.inv d.X) (d.X.length-d.qq) (d.X.length-d.near)) := by
        rw [d.flipped_seg (show d.near ≤ d.qq by omega) qe]; exact LayLarge.short_winv d.T ax rs
      exact sTop.infix (seg_sub _ (by omega) (by omega))
    have sh26 : S47.Short (ctxR d.T) 26 (seg (d.inv d.X) (Pg.length+ug.length) KR) := by
      rw [← seg_append (d.inv d.X) bf kr2 (by rw [ixl]; dsimp only [KR, N]; omega)]
      exact sd.append shTop
    rw [common_seg lz la (by rw [rl]; dsimp only [KR]; omega)] at sh26
    exact too_short d.T hn og ov lt sh26 (by dsimp only [KR] at cross ⊢; omega)
      (by have := la.length_le; rw [rl] at this
          have eB : (d.inv d.B).length = (winv (ctxR s.val).inv B).length := rfl
          dsimp only [KR]; omega)

theorem guardSpellRS2_proved {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) : GuardSpellRS2 m n := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot gs fl vm sh anc vr pos Pg ug Sg Sg' tr bf sd og p₀ lo hi sp q succ qlt hv ov cross
  let d : Sp12P.Window m n k := ⟨s,A,B,A'',E,B'',V,a₀,a₁,G,L,R,X,L₀,M,R₀,S₀,S₁,kr,mm,s₀,s₃,
    pp,qq,slot.1.1,slot.2.1⟩
  exact Sp12AO.Window.guardSpell_right d odd hn gs pos tr bf sd og

end BurnsideOdd.Sp12AO
