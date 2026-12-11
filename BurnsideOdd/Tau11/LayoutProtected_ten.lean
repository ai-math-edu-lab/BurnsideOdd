import BurnsideOdd.Tau11.LayoutProtected_clip

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h
open CLPREP.Sp11 (PWin)
open CLPREP (cntL cntR c0 c4 ArmL ArmR ClipL ClipR natArms Slot)

theorem not_re_ten {m n r : ℕ} (d : PWin m n r) (floor : 413 ≤ n)
    (ten : d.q + d.kr % d.V.length + 10 * d.V.length + d.w.length ≤ d.q + 11 * d.V.length) :
    ¬ d.rightEnd := by
  rintro ⟨y, hy, b, hb, fb⟩
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have D := d.patData floor
  have vp := d.fw.2.1.1.length_pos
  have yl : d.Y.length = d.V.length := List.length_rotate ..
  have off := Nat.mod_lt d.kr vp
  obtain ⟨U, W, frame, offset⟩ := CoreWide.block_of_midWide d.T d.dec (N := 10) d.kr vp d.fw.2.2.2.1
  change U.length = d.q + d.kr % d.V.length at offset
  have fBase := CoreWide.frame_shift (j := 9) (N := 1) frame
  have rot : d.Y = d.V.drop (d.kr % d.V.length) ++ d.V.take (d.kr % d.V.length) := by
    show d.V.rotate d.kr = _
    rw [← List.rotate_mod]
    exact List.rotate_eq_drop_append_take off.le
  have wpre : d.w <+: d.V.drop (d.kr % d.V.length) := by
    apply List.prefix_of_prefix_length_le (l₃ := d.Y)
    · rw [D.eq]; exact List.prefix_append _ _
    · rw [rot]; exact List.prefix_append _ _
    · rw [List.length_drop]; omega
  obtain ⟨r', hr'⟩ := wpre
  have word : cZ d.T (tieCR d.T) d.dec d.left d.middle d.right =
      (U ++ GapMid.pw d.Y 9) ++ Pat d.Y d.w 1 ++ (r' ++ W) := by
    rw [fBase, ← hr']
    simp only [Pat, GapMid.pw, List.replicate_one, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
  have sp := GapMid.seg_eq word
  have lp := length_pat d.Y d.w 1
  rw [List.length_append, GapMid.length_pw, offset, lp, yl] at sp
  have sub : Pat d.Y d.w 1 <:+: S71d.seg (cZ d.T (tieCR d.T) d.dec d.left d.middle d.right) y
      (q0 d.T d.dec d.left d.middle d.right d.L + 11 * d.V.length) := by
    rw [← sp]
    apply seg_sub
    · change y ≤ _ at hy; norm_num at hy; omega
    · change _ ≤ d.q + 11 * d.V.length; omega
  exact CLPREP.Sp11.not_fraction ax D le_rfl hb (S47.frac_sub fb sub)

end BurnsideOdd.CLPROT
