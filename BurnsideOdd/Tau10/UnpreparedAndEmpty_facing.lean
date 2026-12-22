import BurnsideOdd.Tau10.UnpreparedAndEmpty_protection
import BurnsideOdd.Tau10.UnpreparedAndEmpty_square

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches S47h

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem common_guard (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false) (r : Bool)
    {m : ℕ} {c d U L z S : Wd _} (hc : c ∈ (ctxR s.val).Root) (many : 31≤m)
    (word : row.a.operand r=beforeTail row.a r++(GapMid.pw c m++d)++U)
    (raw : (ctxR s.val).LongOcc 53 (row.a.rawWord r) L z S)
    (inside : L.length+z.length<(armPrefix row.a r).length) :
    ∃ J l₁ l₂ hat s₁ s₂, beforeTail row.a r=L++z++J ∧
      (ctxR s.val).HatOcc L z (J++(GapMid.pw c m++d)++U) l₁ hat s₁ ∧
      (ctxR s.val).HatOcc L z (J++(GapMid.pw c 80++d)++U) l₂ hat s₂ := by
  let C := ctxR s.val
  have slots := (unprepared_data row).2.1
  have edge : beforeTail row.a r=armPrefix row.a r++donorSide row.a r := by
    cases r <;> simp [beforeTail,armPrefix,donorSide,slots,FreeGroup.invRev_append]
  obtain ⟨D,rd⟩ := (arm_prefixes row.a r).1
  have orig := raw
  rw [←rd] at orig
  let tail := donorSide row.a r++((GapMid.pw c m++d)++U)
  obtain ⟨S',fixed⟩ := L519.longOcc_common_prefix (R':=tail) orig inside
  have zpre : L++z <+: armPrefix row.a r :=
    List.prefix_of_prefix_length_le ((raw.1 ▸ List.prefix_append _ _) : L++z <+: row.a.rawWord r)
      (arm_prefixes row.a r).1 (by rw [List.length_append];omega)
  have part : armPrefix row.a r <+: beforeTail row.a r := ⟨donorSide row.a r,edge.symm⟩
  obtain ⟨J,j⟩ := zpre.trans part
  have cut : S'=J++(GapMid.pw c m++d)++U := List.append_cancel_left (as:=L++z) (by
    rw [←fixed.1];dsimp only [tail];rw [←List.append_assoc,←edge,←j];simp only [List.append_assoc])
  have can := operand_old row.a odd floor r
  rw [word,←j] at can
  have maxW := fixed.2.1
  rw [cut] at maxW
  obtain ⟨b,hb,fr,lt⟩ := raw.2.2
  have scanX : row.a.cuts.X ∈ S47.SCan C ((n:ℚ)-115) := row.a.cuts.win.1.2.2.2.1.1.2.2.2.2.1
  have scan : row.a.rawWord r ∈ S47.SCan C ((n:ℚ)-115) := by
    cases r
    · exact scanX
    · change FreeGroup.invRev row.a.cuts.X ∈ _
      simpa only [ctxR_winv] using GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) scanX
  have res := scan.2 b hb z ⟨L,S,raw.1.symm⟩ fr
  have reserve : z.length+31*b.length≤n*b.length := by
    have : (z.length : ℚ)+31*b.length≤(n:ℚ)*b.length := by nlinarith [Nat.cast_nonneg (α:=ℚ) b.length]
    exact_mod_cast this
  obtain ⟨a,b',h,S₁,S₂,eq₁,eq₂⟩ := receiver_guard (hyps s.val (by omega) (by decide) (by omega)).1 rfl rfl
    many hc hb fr (by omega) reserve (by simpa only [List.append_assoc] using can) maxW
  exact ⟨J,a,b',h,S₁,S₂,j.symm,eq₁,eq₂⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
