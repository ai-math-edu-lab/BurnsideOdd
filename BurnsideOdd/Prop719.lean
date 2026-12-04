import BurnsideOdd.Section71d
import BurnsideOdd.RankR

namespace BurnsideOdd

namespace P719

open Ind S71d

section Words

variable {α : Type*} [DecidableEq α]

def lcp : List α → List α → List α
  | [], _ => []
  | _ :: _, [] => []
  | a :: s, b :: t => if a = b then a :: lcp s t else []

theorem lcp_prefix_left : ∀ s t : List α, lcp s t <+: s
  | [], _ => by simp [lcp]
  | _ :: _, [] => by simp [lcp]
  | a :: s, b :: t => by
    simp only [lcp]
    split_ifs with h
    · exact List.cons_prefix_cons.2 ⟨rfl, lcp_prefix_left s t⟩
    · exact List.nil_prefix

theorem lcp_prefix_right : ∀ s t : List α, lcp s t <+: t
  | [], _ => by simp [lcp]
  | _ :: _, [] => by simp [lcp]
  | a :: s, b :: t => by
    simp only [lcp]
    split_ifs with h
    · subst h
      exact List.cons_prefix_cons.2 ⟨rfl, lcp_prefix_right s t⟩
    · exact List.nil_prefix

theorem prefix_lcp : ∀ p s t : List α, p <+: s → p <+: t → p <+: lcp s t
  | [], _, _, _, _ => List.nil_prefix
  | _ :: _, [], _, h, _ => absurd (List.prefix_nil.1 h) (by simp)
  | _ :: _, _ :: _, [], _, h => absurd (List.prefix_nil.1 h) (by simp)
  | x :: p, a :: s, b :: t, h1, h2 => by
    rw [List.cons_prefix_cons] at h1 h2
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    have e : lcp (x :: s) (x :: t) = x :: lcp s t := by simp [lcp]
    rw [e]
    exact List.cons_prefix_cons.2 ⟨rfl, prefix_lcp p s t h1 h2⟩

def lcs (s t : List α) : List α := (lcp s.reverse t.reverse).reverse

theorem lcs_suffix_left (s t : List α) : lcs s t <:+ s := by
  unfold lcs
  rw [← List.reverse_prefix, List.reverse_reverse]
  exact lcp_prefix_left _ _

theorem lcs_suffix_right (s t : List α) : lcs s t <:+ t := by
  unfold lcs
  rw [← List.reverse_prefix, List.reverse_reverse]
  exact lcp_prefix_right _ _

theorem suffix_lcs {p s t : List α} (h1 : p <:+ s) (h2 : p <:+ t) : p <:+ lcs s t := by
  unfold lcs
  rw [← List.reverse_prefix, List.reverse_reverse]
  exact prefix_lcp _ _ _ (List.reverse_prefix.2 h1) (List.reverse_prefix.2 h2)

def dR (C A : List α) : List α := C.drop (lcp C A).length

def dQ (C A B : List α) : List α := lcs (dR C A) B

def dM (C A B : List α) : List α := (dR C A).take ((dR C A).length - (dQ C A B).length)

theorem C_eq_PR (C A : List α) : C = lcp C A ++ dR C A :=
  (List.prefix_iff_eq_append.1 (lcp_prefix_left C A)).symm

omit [DecidableEq α] in
theorem take_len_sub (Y Q : List α) : (Y ++ Q).take ((Y ++ Q).length - Q.length) = Y := by
  rw [List.length_append, Nat.add_sub_cancel]
  exact List.take_left' rfl

omit [DecidableEq α] in
theorem suffix_split {R Q : List α} (h : Q <:+ R) : R = R.take (R.length - Q.length) ++ Q := by
  obtain ⟨Y, rfl⟩ := h
  rw [take_len_sub]

theorem R_eq_MQ (C A B : List α) : dR C A = dM C A B ++ dQ C A B :=
  suffix_split (lcs_suffix_left (dR C A) B)

theorem decomp (C A B : List α) : C = lcp C A ++ dM C A B ++ dQ C A B := by
  rw [List.append_assoc, ← R_eq_MQ]
  exact C_eq_PR C A

theorem dQ_suffix (C A B : List α) : dQ C A B <:+ B := lcs_suffix_right _ _

end Words

section Rank

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)

def Hyp719 (A B A'' E B'' : Wd m) : Prop :=
  A ∈ D.Can ∧ B ∈ D.Can ∧ A'' <+: A ∧ B'' <:+ B ∧ FreeMod n T.Rel τ k E ∧
    A'' ++ E ++ B'' ∈ T.Can k

def mid (A'' E B'' : Wd m) : Wd m := dM (D.can (A'' ++ E ++ B'')) A'' B''

end Rank

section Concrete

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
  (dec : Wd m → Wd m → Dec10 m)

theorem cyclFree_of_free {D : RankData m} {E : Wd m} (hE : FreeMod n T.Rel τ k E) :
    CyclFree T D E :=
  fun V hV _ hrel => (fr_of_lower T D hE).2 V hV (fun j h1 h2 => hrel j h1 h2)

end Concrete

section NoTurn

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
  (dec : Wd m → Wd m → Dec10 m)

theorem freeR_of_freeMod (hn : 1 ≤ n) {E : Wd m} (hE : FreeMod n T.Rel τ k E) :
    RankR.FreeR T E := by
  intro c hc
  have hc' : (List.replicate n c).flatten ∈ (setData T (RankR.D0 T)).Rel (k + 1) := by
    rw [setData_rel_succ]
    exact (RankR.mem_root T).1 hc
  have hE' : FreeMod n (setData T (RankR.D0 T)).Rel τ k E :=
    ⟨hE.1, fun a ha hrel => hE.2 a ha (fun j h1 h2 => by
      have := hrel j h1 h2
      rwa [setData_rel_of_le T _ h2] at this)⟩
  exact (setData T (RankR.D0 T)).toTower.freeMod_no_root_pow hn (RankR.ih3 T hn)
    (Nat.lt_succ_self k) hE' hc'

theorem short_of_freeMod (hτ : 2 ≤ τ) (hτn : τ ≤ n) {E : Wd m} (hE : FreeMod n T.Rel τ k E) :
    S47.Short (RankR.ctxR T) τ E :=
  RankR.short_of_freeR T hτ hτn (freeR_of_freeMod T (by omega) hE)

end NoTurn

end P719

end BurnsideOdd
