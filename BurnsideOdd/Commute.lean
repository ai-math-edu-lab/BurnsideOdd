import BurnsideOdd.Isolation

namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.cls_winv (hC : C.Axioms) (w : List α) :
    C.cls (winv C.inv w) = (C.cls w)⁻¹ := by
  induction w with
  | nil =>
    have e : winv C.inv ([] : List α) = [] := rfl
    rw [e, hC.cls_nil, inv_one]
  | cons a t ih =>
    have e : a :: t = [a] ++ t := rfl
    have e2 : winv C.inv [a] = [C.inv a] := rfl
    rw [e, winv_append, hC.cls_append, hC.cls_append, ih, e2, hC.cls_inv, mul_inv_rev]

theorem Axioms.cls_compl (hC : C.Axioms) {a u v : List α} (h : C.IsCompl a u v) :
    C.cls v = (C.cls (List.replicate C.n a).flatten)⁻¹ * C.cls u := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [hC.cls_winv, ← hw, hC.cls_append]
  group

theorem Axioms.cls_turn (hC : C.Axioms) {a u v : List α} (h : C.IsCompl a u v)
    (L R : List α) :
    C.cls (C.can (L ++ v ++ R)) =
      C.cls L * (C.cls (List.replicate C.n a).flatten)⁻¹ * C.cls u * C.cls R := by
  rw [hC.can_cls, hC.cls_append, hC.cls_append, hC.cls_compl h]
  group

end RankCtx

end BurnsideOdd
