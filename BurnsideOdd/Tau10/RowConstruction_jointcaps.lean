import BurnsideOdd.Tau10.RowConstruction_opposite
import BurnsideOdd.Tau10.RowConstruction_family
import BurnsideOdd.Tau10.RowConstruction_protected

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

theorem no_both_inner (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (both : ∀ r, a.clipped r) (t : Trims a) (many : ∀ r, 1 < ((a.arm r).marks w).card)
    (blocked : ¬(Reader (ctxR s.val) (a.operand false) (armPrefix a false) ∧
      Reader (ctxR s.val) (a.operand true) (armPrefix a true))) :
    t.inner false=0 ∨ t.inner true=0 := by
  by_contra! nonzero
  have rd (r : Bool) (nz : t.inner r≠0) := two_clip_reader a floor tight both many r
    ((t.maxInner r (both r)).1.resolve_left nz)
  exact blocked ⟨rd false nonzero.1,rd true nonzero.2⟩

theorem two_clip_six (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V) (old : Original a)
    (both : ∀ r, a.clipped r) (t : Trims a)
    (blocked : ¬(Reader (ctxR s.val) (a.operand false) (armPrefix a false) ∧
      Reader (ctxR s.val) (a.operand true) (armPrefix a true))) :
    net t false+net t true ≤ 6 := by
  have ⟨ac,nc⟩ := arm_caps a odd floor tight old t
  have cap (r : Bool) : net t r ≤ 4 := by simpa only [both,ite_true] using ac r
  have l := cap false
  have h := cap true
  by_cases many : ∀ r, 1 < ((a.arm r).marks w).card
  · rcases no_both_inner a floor tight both t many blocked with nil|nil
    · have := nc false (both false) nil; omega
    · have := nc true (both true) nil; omega
  push_neg at many
  obtain ⟨r,low⟩ := many
  have cost := net_add_debit a t r
  cases r <;> omega

theorem u_two_clip_sites (odd : n%2=1) (floor : 377 ≤ n) (hp : TightCase w false)
    (sp : UnpreparedSpelling a.cuts a.ops a.p) (both : ∀ r, a.clipped r) (t : Trims a) :
    ∃ r : Bool, net t r=4 ∧ net t (!r)=2 ∧ t.inner (!r)=0 ∧
      ∃ i ∈ (a.arm (!r)).marks w, (∀ j ∈ (a.arm (!r)).marks w, if !r then i ≤ j else j ≤ i) ∧
        untouched a (!r) i := by
  have old := original_u a sp
  have blocked := u_readers_incompatible a floor sp
  have co := two_clip_six a odd floor hp.1 old both t blocked
  have clipsEq : clips a=2 := by simp [clips,bit,both]
  obtain ⟨_,_,_,sat⟩ := u_saturation a floor sp t (by omega)
  obtain ⟨ac,nc⟩ := arm_caps a odd floor hp.1 old t
  have cap (r : Bool) : net t r ≤ 4 := by simpa only [both,ite_true] using ac r
  have l := cap false
  have h := cap true
  have many (r : Bool) : 1 < ((a.arm r).marks w).card := by
    have := net_add_debit a t r; cases r <;> omega
  rcases no_both_inner a floor hp.1 both t many blocked with nil|nil
  · have := nc false (both false) nil
    exact ⟨true,by omega,by simpa using (show net t false=2 by omega),nil,
      innermost_clear a floor hp.1 t false (both false) nil (by omega)⟩
  · have := nc true (both true) nil
    exact ⟨false,by omega,by simpa using (show net t true=2 by omega),nil,
      innermost_clear a floor hp.1 t true (both true) nil (by omega)⟩

end BurnsideOdd.TenRows.RowConstruction
