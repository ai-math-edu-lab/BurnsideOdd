import BurnsideOdd.Tau11.LayoutProtected_prot2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E S47h
open CLUnprep (arm_test inverse_can Reads34 guard_entry_bound11 occ_segment)
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin
open CLPREP (cntL cntR c0 c4 cutAt ArmL ArmR ClipL ClipR natArms Slot)

section Ten
variable {m n r : ℕ}

theorem spellMid (d : PWin m n r) (hn : 413 ≤ n) {j K : ℕ} (hj : j + K ≤ 10)
    (fits : d.q + d.kr % d.V.length + (j+K) * d.V.length + d.w.length ≤ d.q + 11 * d.V.length) :
    seg d.C (d.q + d.kr % d.V.length + j * d.V.length)
      (d.q + d.kr % d.V.length + j * d.V.length + (Pat d.Y d.w K).length) = Pat d.Y d.w K := by
  have D := d.patData hn
  have vp := d.fw.2.1.1.length_pos
  have yl : d.Y.length = d.V.length := List.length_rotate ..
  have off := Nat.mod_lt d.kr vp
  obtain ⟨U, W, frame, offset⟩ := CoreWide.block_of_midWide d.T d.dec (N := 10) d.kr vp d.fw.2.2.2.1
  change U.length = d.q + d.kr % d.V.length at offset
  have lp := length_pat d.Y d.w K
  rcases Nat.lt_or_ge (j + K) 10 with hBase | hMid
  · obtain ⟨S, word, len⟩ := CoreWide.core_word frame D.eq (by omega : j+K+1 ≤ 10)
    have spell := GapMid.seg_eq word
    rw [len, yl, offset] at spell
    exact spell
  · have eMid : (10 : ℕ) = j + K := by omega
    rw [eMid] at frame
    have fs := CoreWide.frame_shift (j := j) (N := K) frame
    have rot : d.Y = d.V.drop (d.kr % d.V.length) ++ d.V.take (d.kr % d.V.length) := by
      show d.V.rotate d.kr = _
      rw [← List.rotate_mod]
      exact List.rotate_eq_drop_append_take off.le
    have eMid' : j + K = 10 := by omega
    rw [eMid'] at fits
    have wpre : d.w <+: d.V.drop (d.kr % d.V.length) := by
      apply List.prefix_of_prefix_length_le (l₃ := d.Y)
      · rw [D.eq]; exact List.prefix_append _ _
      · rw [rot]; exact List.prefix_append _ _
      · rw [List.length_drop]; omega
    obtain ⟨r', hr'⟩ := wpre
    have word : cZ d.T (tieCR d.T) d.dec d.left d.middle d.right =
        (U ++ GapMid.pw d.Y j) ++ Pat d.Y d.w K ++ (r' ++ W) := by
      rw [fs, ← hr']
      simp only [Pat, List.append_assoc]
    have spell := GapMid.seg_eq word
    rw [List.length_append, GapMid.length_pw, offset, yl] at spell
    exact spell

theorem placeMid (d : PWin m n r) (hn : 413 ≤ n) {K j x : ℕ} (hj : j + K ≤ 10)
    (eq : x = d.q + d.kr % d.V.length + j * d.V.length) (lo : d.c ≤ x)
    (hi : x + (Pat d.Y d.w K).length ≤ d.b)
    (fits : x + (Pat d.Y d.w K).length ≤ d.q + 11 * d.V.length) (anch : ¬ d.ev < d.b) :
    PWin.Placement d K (d.pp + (x - d.c)) := by
  let p := d.pp + (x - d.c)
  have yl : d.Y.length = d.V.length := List.length_rotate ..
  have off := Nat.mod_lt d.kr d.fw.2.1.1.length_pos
  have pl := length_pat d.Y d.w K
  rw [yl] at pl
  have xq : d.q ≤ x := by omega
  have xe : x + (Pat d.Y d.w K).length ≤ d.ev := by dsimp [ev]; omega
  have sp : seg d.C x (x + (Pat d.Y d.w K).length) = Pat d.Y d.w K := by
    subst eq
    exact spellMid d hn hj (by rw [Nat.add_mul]; omega)
  refine ⟨by dsimp [near]; omega, by dsimp [far]; omega, (d.align lo hi).symm.trans sp, ?_,
    fun h => absurd h anch⟩
  intro clip c hc fc
  have wv := (d.patData hn).w_le
  rw [yl] at wv
  have equ := d.mapped (i := d.q) (e := x + d.w.length) clip.le (by omega) (by omega)
  change FracPower c (seg d.X d.near (p + d.w.length)) at fc
  rw [show d.near = d.pp + (d.q - d.c) by dsimp [near]; omega,
    show p + d.w.length = d.pp + (x + d.w.length - d.c) by dsimp [p]; omega, ← equ] at fc
  exact ⟨x + d.w.length, by change d.q + d.kr % d.V.length + d.w.length ≤ _; omega,
    by change _ ≤ d.ev; omega, c, hc, fc⟩

theorem left_test_at (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) {A D tail : Wd m}
    (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : A=d.l₀++D++tail)
    {K p : ℕ} (pl : PWin.Placement d K p) (room : p+(Pat d.Y d.w K).length≤d.l₀.length)
    (pair : (ol d)+1≤K)
    (inner : (ol d)+3≤K ∨ ((1<d.nr ∨ (¬ d.ev<d.b ∧ d.l₀.length+d.mid.length < d.qq)) ∧ S47.Short (ctxR d.T) 11 D ∧
      ¬ Reads34 (ctxR d.T) (d.l₀++D) tail)) :
    False := by
  classical
  have len := length_pat d.Y d.w K
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo := pl.near_le
  have en := pl.le_far
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.left_guard hn (by omega : 1≤K) (ppf.trans lo) (le_min (by omega) room)
  have lz : d.l₀ <+: d.X := ⟨_,by rw [d.fw.2.2.2.2.2.1.1,List.append_assoc]⟩
  apply arm_test d.T d.stage.property.1 odd hn (d.patData hn) pl.spell lz eq room en lo ppf (fe.trans qe)
    (d.raw_short hn (by omega)) d.fw.2.2.2.2.1 can tr bf sd pair
  · by_cases clip : d.c<d.q
    · by_cases mark : d.leftEnd
      · left;simp [ol,CLUnprep.outer,clip,mark]
      · right;right
        exact ⟨by simp [ol,CLUnprep.outer,clip,mark],fun c hc fc => mark (pl.left clip c hc fc)⟩
    · right;left;dsimp [near];omega
  · rcases inner with h|⟨two,ds,noread⟩
    · exact Or.inl h
    rcases two with two|⟨anch,strict⟩
    · obtain ⟨t,other,after⟩ := d.right_place hn two
      have stop := other.le_far
      right;refine ⟨by omega,Or.inl ?_,ds,noread⟩
      intro c hc fc
      apply CLPREP.Sp11.not_fraction (hyps d.T (by omega) (by decide) (by omega)).1 (d.patData hn) le_rfl hc
      rw [←other.spell]
      exact S47.frac_sub fc (seg_sub _ (by omega) stop)
    · have farq : d.far = d.qq := by dsimp only [PWin.far,PWin.b,PWin.c,PWin.ev] at *; omega
      right;refine ⟨by omega,Or.inr ?_,ds,noread⟩
      intro b v oc hb hbl hfar
      exact right_escape0 d hn anch (by omega) pl room strict oc hb hbl hfar

end Ten

section Prot

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

theorem prot_ten (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (sh : ShapeA (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄)
    (clip : ClipL w g) (nr : ¬ ClipR w g W₁ W₂ W₃ W₄) (ten : TenL w g) :
    cntL w g ≤ 3 ∧ (cntL w g = 3 → CLPREP.LE w) := by
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨A₀, D, tail, cA, hA₀, sD, nrd⟩ := leftRead_of_shape11 w g floor slot two sh
  have strict := strict_of_armR w g slot.1.2.1 hM ar
  have anch : ¬ (pw w g slot.1.2.1).ev < (pw w g slot.1.2.1).b := fun hb => by
    apply nr; unfold ArmR at ar; unfold ClipR
    exact ⟨lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le ar (min_le_left _ _)), hb⟩
  have hc : (pw w g slot.1.2.1).c < (pw w g slot.1.2.1).q := clip.1
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  have wp := wpos floor w
  have ol2 : ol (pw w g slot.1.2.1) ≤ 2 := by
    unfold ol CLUnprep.outer; split_ifs <;> omega
  have b : cntL w g ≤ ol (pw w g slot.1.2.1) + 1 := by
    by_contra! many
    have hz : ∀ j, zf w (j+1) = zf w j + w.V.length := fun j => by
      simp only [zf, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    obtain ⟨j, hj, lo, hi⟩ : ∃ j, j + (ol (pw w g slot.1.2.1) + 1) ≤ 10 ∧
        max w.q g.raw ≤ zf w j ∧
        zf w (j + (ol (pw w g slot.1.2.1) + 1)) + w.mark.length ≤
          min (w.q + 11*w.V.length) (c0 g) := by
      by_contra! hcon
      have := Sp12D.inside_card_le (K := ol (pw w g slot.1.2.1) + 1) hz
        (fun j hj ha hb => absurd hb (not_le.mpr (hcon j hj ha)))
      exact absurd this (not_le.mpr many)
    have zs : zf w (j + (ol (pw w g slot.1.2.1) + 1)) =
        zf w j + (ol (pw w g slot.1.2.1) + 1) * w.V.length := by
      simp only [zf, Nat.add_mul, Nat.add_assoc]
    have lp := length_pat (pw w g slot.1.2.1).Y (pw w g slot.1.2.1).w (ol (pw w g slot.1.2.1) + 1)
    have yl : (pw w g slot.1.2.1).Y.length = w.V.length := List.length_rotate ..
    rw [yl] at lp
    have c0e := c0_eq w g slot.1.2.1
    have pq := (pw w g slot.1.2.1).stretch.1.2.2.1
    have k1 : (pw w g slot.1.2.1).k₁ ≤ (pw w g slot.1.2.1).l₀.length ∨
        (pw w g slot.1.2.1).k₁ = (pw w g slot.1.2.1).pp := by
      simp only [CLPREP.Sp11.PWin.k₁, WinLow.cut1]; omega
    have wm : (pw w g slot.1.2.1).w.length = w.mark.length := rfl
    have hk : (pw w g slot.1.2.1).k₁ ≤ (pw w g slot.1.2.1).qq ∧ ((pw w g slot.1.2.1).pp < (pw w g slot.1.2.1).k₁ → (pw w g slot.1.2.1).k₁ ≤ (pw w g slot.1.2.1).l₀.length) := by
      simp only [CLPREP.Sp11.PWin.k₁, WinLow.cut1]; omega
    have hi' : zf w j + ((ol (pw w g slot.1.2.1) + 1) * w.V.length + w.mark.length) ≤ c0 g := by
      have := le_trans hi (min_le_right _ _); rw [zs] at this; omega
    have hf : zf w j + ((ol (pw w g slot.1.2.1) + 1) * w.V.length + w.mark.length) ≤ w.q + 11*w.V.length := by
      have := le_trans hi (min_le_left _ _); rw [zs] at this; omega
    have lo' : g.raw ≤ zf w j := le_trans (le_max_right _ _) lo
    have lo'' : w.q ≤ zf w j := le_trans (le_max_left _ _) lo
    rw [c0e] at hi'
    have k1q := hk.1
    have k1l := hk.2
    have pl := placeMid (pw w g slot.1.2.1) floor (K := ol (pw w g slot.1.2.1) + 1) (j := j) (x := zf w j) hj rfl lo'
      (by rw [lp]; dsimp only [pw, zf, AssemblyGeometry.Window.mark, AssemblyGeometry.ProductCuts.raw, CLPREP.Sp11.PWin.k₁, WinLow.cut1, CLPREP.Sp11.PWin.c, CLPREP.Sp11.PWin.b, CLPREP.Sp11.PWin.ev, CLPREP.Sp11.PWin.q, CLPREP.Sp11.PWin.Y, CLPREP.Sp11.PWin.w] at *; omega)
      (by rw [lp]; dsimp only [pw, zf, AssemblyGeometry.Window.mark, AssemblyGeometry.ProductCuts.raw, CLPREP.Sp11.PWin.k₁, WinLow.cut1, CLPREP.Sp11.PWin.c, CLPREP.Sp11.PWin.b, CLPREP.Sp11.PWin.ev, CLPREP.Sp11.PWin.q, CLPREP.Sp11.PWin.Y, CLPREP.Sp11.PWin.w] at *; omega) anch
    apply left_test_at (pw w g slot.1.2.1) odd floor cA hA₀ pl
      (by rw [lp]
          dsimp only [pw, zf, AssemblyGeometry.Window.mark, AssemblyGeometry.ProductCuts.raw, CLPREP.Sp11.PWin.k₁, WinLow.cut1, CLPREP.Sp11.PWin.c, CLPREP.Sp11.PWin.b, CLPREP.Sp11.PWin.ev, CLPREP.Sp11.PWin.q, CLPREP.Sp11.PWin.Y, CLPREP.Sp11.PWin.w] at *
          by_cases hpk : g.pp < max g.pp (min g.left.length g.qq)
          · have := k1l hpk; omega
          · omega)
      le_rfl (Or.inr ⟨Or.inr ⟨anch, strict⟩, sD, nrd⟩)
  by_cases hle : (pw w g slot.1.2.1).leftEnd
  · have o2 : ol (pw w g slot.1.2.1) = 2 := by simp [ol, CLUnprep.outer, hc, hle]
    exact ⟨by omega, fun _ => hle⟩
  · have o1 : ol (pw w g slot.1.2.1) = 1 := by simp [ol, CLUnprep.outer, hc, hle]
    exact ⟨by omega, fun h3 => absurd h3 (by omega)⟩

end Prot

end BurnsideOdd.CLPROT
