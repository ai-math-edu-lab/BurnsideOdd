import BurnsideOdd.Tau10.EqualityRows_common

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

def ClipRest (s : Final5.Stage3 m n 10 (k+1)) (Xo W Co P : Wd m) : Prop :=
  ∃ U F d : Wd m, U ++ F ++ GapMid.pw d 10 <+: Co ∧ (ctxR s.val).Sep F ∧
    d ∈ (ctxR s.val).Root ∧ P.length < (U ++ F ++ GapMid.pw d 10).length ∧
    (∀ i v, OccAt (ctxR s.val) 53 Xo i v → i < (U ++ F ++ GapMid.pw d 10).length →
      i + v.length ≤ U.length) ∧
    (∀ i v, OccAt (ctxR s.val) 53 W i v → i < (U ++ F ++ GapMid.pw d 10).length →
      i + v.length ≤ U.length)

variable {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} {g : ProductCuts w} {A B : Wd m}

section

variable {α : Type*} [LinearOrder α] {C : RankCtx α}

theorem occ_seg_eq {θ : ℕ} {A : List α} {i : ℕ} {v : List α} (h : OccAt C θ A i v) :
    S71d.seg A i (i + v.length) = v := by
  obtain ⟨P, S, hl, rfl⟩ := h
  exact S71d.seg_eq hl.1 rfl rfl

theorem occ_seg {θ : ℕ} {A : List α} {i : ℕ} {v : List α} (h : OccAt C θ A i v)
    {a b : ℕ} (ha : i ≤ a) (hb : b ≤ i + v.length) : S71d.seg A a b <:+: v := by
  have e := occ_seg_eq h
  rw [← e]
  exact S71d.seg_sub A ha hb

theorem seg_prefix (Co r : List α) {a b : ℕ} (hb : b ≤ Co.length) :
    S71d.seg (Co ++ r) a b = S71d.seg Co a b := by
  unfold S71d.seg
  rw [List.take_append_of_le_length hb]

theorem clear_word {θ : ℕ} (θUpper : 12 ≤ θ) {Y Z U : List α} {Q E v : ℕ}
    (ZE : Z.length + 2*v ≤ E) (QE : Q + 2*v ≤ E)
    (sh : ∀ a b, Q ≤ a → a ≤ b → b ≤ E → S47.Short C 12 (S71d.seg Y a b))
    (nf : ∀ a b, Q ≤ a → a + 2*v ≤ b → b ≤ E → ¬ C.IsFrac (S71d.seg Y a b))
    (entry : ∀ i u, OccAt C θ Y i u → i < Q → i + u.length < Q + 2*v → i + u.length ≤ U.length) :
    ∀ i u, OccAt C θ Y i u → i < Z.length → i + u.length ≤ U.length := by
  intro i u o iz
  obtain ⟨c, hc, fc, big⟩ := o.root
  by_cases iQ : i < Q
  · by_cases far : Q + 2*v ≤ i + u.length
    · exact absurd ⟨c, hc, S47.frac_sub fc (occ_seg o (le_of_lt iQ) far)⟩
        (nf Q (Q + 2*v) le_rfl le_rfl QE)
    · exact entry i u o iQ (by omega)
  · by_cases fin : i + u.length ≤ E
    · have s := sh i (i + u.length) (by omega) (by omega) fin c hc u
        (by rw [occ_seg_eq o]) fc
      have := Nat.mul_le_mul_right c.length θUpper
      omega
    · exact absurd ⟨c, hc, S47.frac_sub fc (occ_seg o (le_of_lt iz) (by omega))⟩
        (nf Z.length E (by omega) ZE le_rfl)

theorem clip_core {θ : ℕ} (θUpper : 12 ≤ θ) {Xo W Co rX rW Z U : List α} {Q E E' v : ℕ}
    (hX : Xo = Co ++ rX) (hW : W = Co ++ rW)
    (EC : E' ≤ Co.length) (EE : E' ≤ E)
    (ZE : Z.length + 2*v ≤ E') (QE : Q + 2*v ≤ E')
    (sh : ∀ a b, Q ≤ a → a ≤ b → b ≤ E → S47.Short C 12 (S71d.seg Xo a b))
    (nf : ∀ a b, Q ≤ a → a + 2*v ≤ b → b ≤ E → ¬ C.IsFrac (S71d.seg Xo a b))
    (entry : ∀ i u, OccAt C θ Xo i u → i < Q → i + u.length < Q + 2*v →
      i + u.length ≤ U.length) :
    (∀ i u, OccAt C θ Xo i u → i < Z.length → i + u.length ≤ U.length) ∧
    (∀ i u, OccAt C θ W i u → i < Z.length → i + u.length ≤ U.length) := by
  have segW : ∀ a b, b ≤ E' → S71d.seg W a b = S71d.seg Xo a b := by
    intro a b hb
    rw [hW, hX, seg_prefix Co rW (by omega), seg_prefix Co rX (by omega)]
  refine ⟨clear_word θUpper (by omega) (by omega) sh nf entry, ?_⟩
  refine clear_word (E := E') θUpper ZE QE
    (fun a b h1 h2 h3 => by rw [segW a b h3]; exact sh a b h1 h2 (by omega))
    (fun a b h1 h2 h3 => by rw [segW a b h3]; exact nf a b h1 h2 (by omega)) ?_
  intro i u o iQ ie
  obtain ⟨P, S, hl, hP⟩ := o
  rw [hW] at hl
  obtain ⟨S', hl'⟩ := L519.longOcc_common_prefix (R' := rX) hl (by omega)
  exact entry i u ⟨P, S', by rw [hX]; exact hl', hP⟩ iQ ie

end

end BurnsideOdd.TenRows.EqualityRows
