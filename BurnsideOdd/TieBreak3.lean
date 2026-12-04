import BurnsideOdd.TieBreak2
import BurnsideOdd.HatEnds
import BurnsideOdd.ComplWord

set_option linter.style.haveILetI false

namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α}

theorem IsCompl.unique {a u v v₂ : List α} (h : C.IsCompl a u v) (h₂ : C.IsCompl a u v₂) :
    v₂ = v := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w₂, hw₂, rfl⟩ := h₂
  rw [← hw] at hw₂
  rw [List.append_cancel_left hw₂]

theorem Axioms.hatDec_unique (hC : C.Axioms) {θ : ℕ} {X P u S r : List α}
    (H : C.WordHyp θ X) (h : C.LongOcc θ X P u S) {v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' x₁ w₁ P' S' : List α}
    (hr : r ∈ C.Root) (hv : C.IsCompl r u v) (T : C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hL : L' ++ D₃ = P' ++ x₁) (hM : C.MaxOcc P' (x₁ ++ v' ++ w₁) S')
    {vq Lq F₁ F₂ F₃ vq' G₁ G₂ G₃ Rq' xq wq Pq Sq : List α} (hvq : C.IsCompl r u vq)
    (Tq : C.Type2 P S vq Lq F₁ F₂ F₃ vq' G₁ G₂ G₃ Rq') (hLq : Lq ++ F₃ = Pq ++ xq)
    (hMq : C.MaxOcc Pq (xq ++ vq' ++ wq) Sq) :
    vq = v ∧ P' = Pq ∧ x₁.length + F₂.length = xq.length + D₂.length := by
  have e : vq = v := hv.unique hvq
  subst vq
  obtain ⟨b, hb, hfb, hθb⟩ := h.2.2
  have hsemi := H.semi P u S b h.1 h.2.1 hb hfb hθb
  replace hsemi := budget_le (C.semiDepth_ge θ) hsemi
  have := (by ring : (4 * C.S + 3 * C.τ + 4) * b.length =
      4 * (C.S * b.length) + 3 * (C.τ * b.length) + 4 * b.length)
  have hθ := H.θ_low
  have hbl := (hC.root_primitive b hb).length_pos
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, -, -, -⟩ := lin_S C.S C.τ b.length
  have hθb' : (C.τ + 1) * b.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hθb
  have hal : r.length = b.length := hC.root_length_eq hb hr hfb (RankCtx.IsCompl.fracPower hv) hθb'
  have hc₀ := hC.root_inv r hr
  have hc₀l : (winv C.inv r).length = r.length := winv_length _ _
  have hc₀pos : 0 < (winv C.inv r).length := by rw [hc₀l, hal]; exact hbl
  have hvb : v <+: (List.replicate C.n (winv C.inv r)).flatten := ⟨_, hv.append_winv⟩
  have hlen := hv.length
  rw [hal] at hlen
  have iD₂ : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have hD₂ : D₂.length < C.S * (winv C.inv r).length :=
    hC.runs T.side_D₂ hc₀ ⟨C.n, iD₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  have hcost := hC.cost_remainder hr hv T
  have hvl := T.length_v
  rw [hal] at hcost
  obtain ⟨δ, ρ, hv's, hδ⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hc₀pos
    (show D₂ ++ v' ++ (E₁ ++ winv C.inv u) = (List.replicate C.n (winv C.inv r)).flatten by
      rw [← hv.append_winv, T.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hD₂) (by rw [hc₀l, hal]; omega)
  have iF₂ : F₂ <:+: v := ⟨[], vq' ++ G₁, by simp [Tq.hv]⟩
  have hF₂ : F₂.length < C.S * (winv C.inv r).length :=
    hC.runs Tq.side_D₂ hc₀ ⟨C.n, iF₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  have hcostq := hC.cost_remainder hr hv Tq
  have hvlq := Tq.length_v
  rw [hal] at hcostq
  obtain ⟨δq, ρq, hvqs, hδq⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hc₀pos
    (show F₂ ++ vq' ++ (G₁ ++ winv C.inv u) = (List.replicate C.n (winv C.inv r)).flatten by
      rw [← hv.append_winv, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hF₂) (by rw [hc₀l, hal]; omega)
  obtain ⟨hPP, hl⟩ := hC.hat_anchor_left hc₀ T Tq hL hv's hδ hM hLq hvqs hδq hMq
  exact ⟨rfl, hPP, hl⟩

theorem Axioms.hatOff_unique (hC : C.Axioms) {θ : ℕ} {X P u S r : List α} {q q' : ℤ}
    (H : C.WordHyp θ X) (h : C.LongOcc θ X P u S) (hq : C.HatOff P u S r q)
    (hq' : C.HatOff P u S r q') : q' = q := by
  obtain ⟨v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, P', S', hr, hv, T, hL, -, hM, rfl⟩ := hq
  obtain ⟨vq, Lq, F₁, F₂, F₃, vq', G₁, G₂, G₃, Rq', xq, wq, Pq, Sq, -, hvq, Tq, hLq, -, hMq,
    rfl⟩ := hq'
  obtain ⟨-, -, hl⟩ := hC.hatDec_unique H h hr hv T hL hM hvq Tq hLq hMq
  omega

end RankCtx

namespace TC

variable {C : RankCtx α}

theorem double_hat_off (K : Std C) {L u R Pg g Sg P₂ z S₂ b : List α}
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hb : b ∈ C.Root) (hfb : FracPower b u)
    (hlo : (2 * C.S + C.τ + 1) * b.length ≤ u.length)
    (hhi : u.length + (2 * C.S + C.τ + 2) * b.length ≤ C.n * b.length)
    (hgb : g.length + (3 * C.S + C.τ + 2) * b.length ≤ C.n * b.length)
    {a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' x₁ w₁ : List α} (ha : a ∈ C.Root) (hv : C.IsCompl a u v)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') (hLh : L' ++ D₃ = Pg ++ x₁)
    (hRh : E₃ ++ R' = w₁ ++ Sg) (hg : g = x₁ ++ v' ++ w₁) (hMg : C.MaxOcc Pg g Sg)
    {c' ŵ L'' F₁ F₂ F₃ vr G₁ G₂ G₃ R'' xz wz : List α} (hc' : c' ∈ C.Root)
    (hŵ : C.IsCompl c' g ŵ) (Tr : C.Type2 Pg Sg ŵ L'' F₁ F₂ F₃ vr G₁ G₂ G₃ R'')
    (hLz : L'' ++ F₃ = P₂ ++ xz) (hRz : G₃ ++ R'' = wz ++ S₂) (hz : z = xz ++ vr ++ wz)
    (hMz : C.MaxOcc P₂ z S₂) :
    P₂ = L ∧ z = u ∧ S₂ = R ∧ xz.length + D₂.length = x₁.length + F₂.length ∧
      ∃ t, t ++ x₁ = (List.replicate C.S (winv C.inv a)).flatten ++ D₂ ∧
        t <+: (List.replicate (C.S + C.S) (winv C.inv a)).flatten ∧
        c' = (winv C.inv a).rotate t.length := by
  have hC := K.ax
  have hbl := (hC.root_primitive b hb).length_pos
  have hτ1 := hC.tau_pos hb
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, -, -, -⟩ := lin_S C.S C.τ b.length
  have e21 : (2 * C.S + C.τ + 1) * b.length = 2 * (C.S * b.length) + C.τ * b.length +
      b.length := by ring
  have e32 : (3 * C.S + C.τ + 2) * b.length = 3 * (C.S * b.length) + C.τ * b.length +
      2 * b.length := by ring
  subst hg
  have hub : (C.τ + 1) * b.length ≤ u.length := by omega
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv) hub
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv T
  have hvl := T.length_v
  rw [hal] at hlen hcost
  have hv' : (C.τ + 1) * a.length ≤ v'.length := by rw [hal]; omega
  have h1a : C.τ * a.length ≤ u.length := by rw [hal]; omega
  have h2a : u.length < C.n * a.length := by rw [hal]; omega
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hm : 0 < (winv C.inv a).length := by rw [hc₀l, hal]; exact hbl
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hfr : C.IsFrac (x₁ ++ v') := RankCtx.isFrac_infix hMg.1 ⟨[], w₁, by simp⟩
  have hinv := hC.inverse_turn_maxOcc ha hA hv T hv' hLh hRh hfr hc' hŵ
  have hx₁ : x₁.length < C.S * a.length :=
    hC.no_swallow ha hA hmax hv h1a h2a T hv' ⟨Pg, hLh.symm⟩ hfr
  rw [hal] at hx₁
  have hD₂v : D₂ <+: v := ⟨v' ++ E₁, by rw [T.hv, List.append_assoc]⟩
  have hD₂pre : D₂ <+: (List.replicate C.n (winv C.inv a)).flatten := hD₂v.trans hvb
  have hD₂ : D₂.length < C.S * (winv C.inv a).length :=
    hC.runs T.side_D₂ hc₀ ⟨C.n, hD₂pre.isInfix⟩ ⟨[], [], by simp⟩
  rw [hc₀l, hal] at hD₂
  have hnb : (2 * C.S + C.τ + 1) * b.length < C.n * b.length := by omega
  have hn : 2 * C.S + C.τ + 1 < C.n := Nat.lt_of_mul_lt_mul_right hnb
  have hpl := hC.prolong_left ha hv T hv' hfr
  have hxS : x₁ <:+ (List.replicate C.S (winv C.inv a)).flatten ++ D₂ := by
    rcases le_total x₁.length C.S with hle | hle
    · obtain ⟨d, hd⟩ : ∃ d, C.S = d + x₁.length := ⟨C.S - x₁.length, by omega⟩
      refine hpl.trans ⟨(List.replicate d (winv C.inv a)).flatten, ?_⟩
      rw [hd, flatten_replicate_add, List.append_assoc]
    · obtain ⟨d, hd⟩ : ∃ d, x₁.length = d + C.S := ⟨x₁.length - C.S, by omega⟩
      have h3 : (List.replicate C.S (winv C.inv a)).flatten ++ D₂ <:+
          (List.replicate x₁.length (winv C.inv a)).flatten ++ D₂ :=
        ⟨(List.replicate d (winv C.inv a)).flatten, by
          rw [hd, flatten_replicate_add, List.append_assoc]⟩
      refine List.suffix_of_suffix_length_le hpl h3 ?_
      rw [List.length_append, length_flatten_replicate, hc₀l, hal]
      omega
  obtain ⟨t, ht⟩ := hxS
  have hD₂S : D₂ <+: (List.replicate C.S (winv C.inv a)).flatten := by
    obtain ⟨d, hd⟩ : ∃ d, C.n = C.S + d := ⟨C.n - C.S, by omega⟩
    have p2 : (List.replicate C.S (winv C.inv a)).flatten <+:
        (List.replicate C.n (winv C.inv a)).flatten :=
      ⟨(List.replicate d (winv C.inv a)).flatten, by rw [hd, flatten_replicate_add]⟩
    exact List.prefix_of_prefix_length_le hD₂pre p2
      (by rw [length_flatten_replicate, hc₀l, hal]; omega)
  obtain ⟨r₀, hr₀⟩ := hD₂S
  have hr : t ++ (x₁ ++ r₀) = (List.replicate (C.S + C.S) (winv C.inv a)).flatten := by
    rw [flatten_replicate_add, ← List.append_assoc, ht, List.append_assoc, hr₀]
  have hpre : t ++ (x₁ ++ v') <+: (List.replicate (C.S + C.n) (winv C.inv a)).flatten := by
    refine ⟨E₁ ++ winv C.inv u, ?_⟩
    have e : t ++ (x₁ ++ v') ++ (E₁ ++ winv C.inv u) = (t ++ x₁) ++ (v' ++ E₁ ++ winv C.inv u) := by
      simp [List.append_assoc]
    rw [e, ht, flatten_replicate_add, ← hv.append_winv, T.hv]
    simp [List.append_assoc]
  obtain ⟨rr, hrr⟩ := prefix_rotate hm hpre
  have hŵ' := hŵ
  obtain ⟨w₀, hw₀, -⟩ := hŵ'
  have hfc' : FracPower c' v' :=
    ⟨C.n, ⟨x₁, w₁ ++ w₀, by rw [← hw₀]; simp [List.append_assoc]⟩⟩
  have hcl : c'.length = (winv C.inv a).length :=
    hC.root_length_eq hc₀ hc' hfv' hfc' (by rw [hc₀l]; exact hv')
  have hroot : c' = (winv C.inv a).rotate t.length :=
    prefix_root_eq (p := x₁ ++ v') (r := rr) (r' := w₁ ++ w₀) hrr
      (by rw [← hw₀]; simp [List.append_assoc])
      (by rw [List.length_rotate]; exact hcl)
      (by rw [List.length_rotate, hc₀l, List.length_append]; omega)
  obtain ⟨d, hddef⟩ : ∃ d, d = winv C.inv c' := ⟨_, rfl⟩
  have hd : d ∈ C.Root := by rw [hddef]; exact hC.root_inv c' hc'
  have hdl : d.length = b.length := by rw [hddef, winv_length, hcl, hc₀l, hal]
  have htp : t <+: (List.replicate (C.S + C.S) (winv C.inv a)).flatten := ⟨_, hr⟩
  have Erot : ∀ m, t ++ (List.replicate m c').flatten =
      (List.replicate m (winv C.inv a)).flatten ++ t := by
    intro m
    rw [hroot]
    exact append_rotate_pow hm htp m
  have Erot' : ∀ m, (List.replicate m d).flatten ++ winv C.inv t =
      winv C.inv t ++ (List.replicate m a).flatten := by
    intro m
    have h3 := congrArg (winv C.inv) (Erot m)
    rw [winv_append, winv_append, winv_pow, winv_pow, winv_winv hC.inv_inv, ← hddef] at h3
    exact h3
  have Er : winv C.inv (x₁ ++ r₀) ++ winv C.inv t = (List.replicate (C.S + C.S) a).flatten := by
    have h3 := congrArg (winv C.inv) hr
    rw [winv_append, winv_pow, winv_winv hC.inv_inv] at h3
    exact h3
  have hv2 := hv
  obtain ⟨wu, hwu, -⟩ := hv2
  obtain ⟨m', hm'⟩ : ∃ m', C.n = (C.S + C.S) + ((C.τ + 1) + m') :=
    ⟨C.n - (C.S + C.S) - (C.τ + 1), by omega⟩
  have hpow : (List.replicate C.n a).flatten = winv C.inv (x₁ ++ r₀) ++
      ((List.replicate (C.τ + 1) d).flatten ++ ((List.replicate m' d).flatten ++
        winv C.inv t)) := by
    have e1 : (List.replicate C.n a).flatten = (List.replicate (C.S + C.S) a).flatten ++
        (List.replicate ((C.τ + 1) + m') a).flatten := by rw [hm', flatten_replicate_add]
    have e2 : (List.replicate (C.τ + 1 + m') d).flatten =
        (List.replicate (C.τ + 1) d).flatten ++ (List.replicate m' d).flatten :=
      flatten_replicate_add _ _ _
    rw [e1, ← Er, List.append_assoc, ← Erot', e2, List.append_assoc]
  have hr₀l := congrArg List.length hr₀
  rw [List.length_append, length_flatten_replicate, hc₀l, hal] at hr₀l
  have hupre : winv C.inv (x₁ ++ r₀) ++ (List.replicate (C.τ + 1) d).flatten <+: u := by
    have p1 : winv C.inv (x₁ ++ r₀) ++ (List.replicate (C.τ + 1) d).flatten <+:
        (List.replicate C.n a).flatten :=
      ⟨(List.replicate m' d).flatten ++ winv C.inv t, by rw [hpow, List.append_assoc]⟩
    have p2 : u <+: (List.replicate C.n a).flatten := ⟨wu, hwu⟩
    refine List.prefix_of_prefix_length_le p1 p2 ?_
    rw [List.length_append, length_flatten_replicate, hdl, winv_length, List.length_append]
    omega
  obtain ⟨ru, hru⟩ := hupre
  have hŵb : ŵ ++ winv C.inv (x₁ ++ v' ++ w₁) = (List.replicate C.n d).flatten := by
    rw [hddef]
    exact hŵ.append_winv
  have hF₂pre : F₂ <:+: (List.replicate C.n d).flatten :=
    ⟨[], vr ++ G₁ ++ winv C.inv (x₁ ++ v' ++ w₁), by rw [← hŵb, Tr.hv]; simp [List.append_assoc]⟩
  have hF₂ : F₂.length < C.S * d.length := hC.runs Tr.side_D₂ hd ⟨C.n, hF₂pre⟩ ⟨[], [], by simp⟩
  have hcostr := hC.cost_remainder hc' hŵ Tr
  have hlenr := hŵ.length
  have hvlr := Tr.length_v
  have hc'l : c'.length = b.length := by rw [hcl, hc₀l, hal]
  rw [hc'l] at hcostr hlenr
  rw [hdl] at hF₂
  have hdpos : 0 < d.length := by rw [hdl]; exact hbl
  obtain ⟨δ'', ρ'', hvr, hδ''⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hdpos
    (show F₂ ++ vr ++ (G₁ ++ winv C.inv (x₁ ++ v' ++ w₁)) = (List.replicate C.n d).flatten by
      rw [← hŵb, Tr.hv]
      simp [List.append_assoc])
    (by rw [hdl]; omega) (by rw [hdl]; omega)
  have hAeq : L ++ u ++ R = L'' ++ F₃ ++ vr ++ G₃ ++ R'' := by rw [← hinv, Tr.hres]
  have hpw : (List.replicate (C.τ + 1) d).flatten = (List.replicate C.τ d).flatten ++ d :=
    flatten_replicate_succ' _ _
  have mA₁ : (L'' ++ F₃ ++ δ'') ++ (List.replicate C.τ d).flatten ++ (d ++ ρ'' ++ G₃ ++ R'') ∈
      C.Can := by
    have e : (L'' ++ F₃ ++ δ'') ++ (List.replicate C.τ d).flatten ++ (d ++ ρ'' ++ G₃ ++ R'') =
        L ++ u ++ R := by
      rw [hAeq, hvr, hpw]
      simp [List.append_assoc]
    rw [e]
    exact hA
  have mA₂ : (L ++ winv C.inv (x₁ ++ r₀)) ++ (List.replicate C.τ d).flatten ++ (d ++ ru ++ R) ∈
      C.Can := by
    have e : (L ++ winv C.inv (x₁ ++ r₀)) ++ (List.replicate C.τ d).flatten ++ (d ++ ru ++ R) =
        L ++ u ++ R := by
      rw [← hru, hpw]
      simp [List.append_assoc]
    rw [e]
    exact hA
  have F1 := congrArg C.cls hLh
  have F2 := congrArg C.cls T.hL
  have F3 := hC.tri_cls _ _ _ T.triD
  have F4 := congrArg C.cls Tr.hL
  have F5 := hC.tri_cls _ _ _ Tr.triD
  have F6 := congrArg C.cls hδ''
  have F7 := congrArg C.cls ht
  have F8 := congrArg C.cls hr₀
  have FBase := congrArg C.cls (Erot C.S)
  have FMid : C.cls (List.replicate C.S d).flatten =
      (C.cls (List.replicate C.S c').flatten)⁻¹ := by
    rw [hddef, ← winv_pow, hC.cls_winv]
  have F11 : C.cls (winv C.inv (x₁ ++ r₀)) = (C.cls x₁ * C.cls r₀)⁻¹ := by
    rw [hC.cls_winv, hC.cls_append]
  simp only [hC.cls_append] at F1 F2 F4 F6 F7 F8 FBase
  have hD₂c : C.cls D₂ = (C.cls (List.replicate C.S (winv C.inv a)).flatten)⁻¹ *
      (C.cls t * C.cls x₁) := eq_inv_mul_of_mul_eq F7.symm
  have hr₀c : C.cls r₀ = (C.cls D₂)⁻¹ * C.cls (List.replicate C.S (winv C.inv a)).flatten :=
    eq_inv_mul_of_mul_eq F8
  have hYc : C.cls (List.replicate C.S c').flatten = (C.cls t)⁻¹ *
      (C.cls (List.replicate C.S (winv C.inv a)).flatten * C.cls t) := eq_inv_mul_of_mul_eq FBase
  have hPgc : C.cls Pg = C.cls L' * C.cls D₃ * (C.cls x₁)⁻¹ := eq_mul_inv_of_mul_eq F1.symm
  have hL''c : C.cls L'' = C.cls Pg * (C.cls F₁)⁻¹ := eq_mul_inv_of_mul_eq F4.symm
  have hδc : C.cls δ'' = (C.cls F₂)⁻¹ * C.cls (List.replicate C.S d).flatten :=
    eq_inv_mul_of_mul_eq F6
  have hcls : C.cls (L'' ++ F₃ ++ δ'') = C.cls (L ++ winv C.inv (x₁ ++ r₀)) := by
    simp only [hC.cls_append]
    rw [F11, hL''c, hδc, ← F5, FMid, hYc, hPgc, ← F3, F2, hr₀c, hD₂c]
    group
  have hW := hC.left_determined hd mA₁ mA₂ hcls
  have hWl := congrArg List.length hW
  have hrul := congrArg List.length hru
  have hvrl := congrArg List.length hvr
  have hLzl := congrArg List.length hLz
  simp only [List.length_append, winv_length, length_flatten_replicate] at hWl hrul hvrl hLzl
  have h₁' : P₂ ++ z ++ S₂ = (L'' ++ F₃ ++ δ'') ++ (List.replicate (C.τ + 1) d).flatten ++
      (ρ'' ++ G₃ ++ R'') := by
    calc P₂ ++ z ++ S₂ = (P₂ ++ xz) ++ vr ++ (wz ++ S₂) := by rw [hz]; simp [List.append_assoc]
      _ = (L'' ++ F₃) ++ (δ'' ++ (List.replicate (C.τ + 1) d).flatten ++ ρ'') ++ (G₃ ++ R'') := by
          rw [← hLz, ← hRz, hvr]
      _ = _ := by simp [List.append_assoc]
  have h₂' : L ++ u ++ R = (L'' ++ F₃ ++ δ'') ++ (List.replicate (C.τ + 1) d).flatten ++
      (ρ'' ++ G₃ ++ R'') := by
    rw [hAeq, hvr]
    simp [List.append_assoc]
  have hzl : z.length = xz.length + vr.length + wz.length := by
    rw [hz]
    simp only [List.length_append]
  have hul : u.length = (x₁ ++ r₀).length + (C.τ + 1) * d.length + ru.length := by
    rw [← hru]
    simp only [List.length_append, winv_length, length_flatten_replicate]
  simp only [List.length_append] at hul
  obtain ⟨hP, hw, hS⟩ := occ_eq_of_piece hC h₁' h₂' hMz hmax
    (by simp only [List.length_append]; omega) (by simp only [List.length_append, length_flatten_replicate]; omega)
    (by simp only [List.length_append]; omega) (by simp only [List.length_append, length_flatten_replicate]; omega)
    hd ⟨C.τ + 1, List.infix_refl _⟩ (by rw [length_flatten_replicate])
  refine ⟨hP, hw, hS, ?_, t, ht, htp, hroot⟩
  have hδl := congrArg List.length hδ''
  simp only [List.length_append, length_flatten_replicate] at hδl
  rw [hdl] at hδl
  have hPl := congrArg List.length hP
  omega

end TC

theorem pow_rotate_prefix {r u w : List α} {n : ℕ} (hal : 0 < r.length)
    (h : u ++ w = (List.replicate n r).flatten) :
    (List.replicate n (r.rotate u.length)).flatten = w ++ u := by
  have h3 := append_rotate_pow hal (⟨w, h⟩ : u <+: (List.replicate n r).flatten) n
  rw [← h, List.append_assoc] at h3
  exact List.append_cancel_left h3

theorem pow_rotate_mul (c : List α) (n M : ℕ) :
    ((List.replicate n c).flatten).rotate (M * c.length) = (List.replicate n c).flatten := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, ← List.rotate_rotate, ih, replicate_flatten_rotate_len]

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.split_left (hC : C.Axioms) {θ : ℕ} {X P u S r : List α}
    (H : C.WordHyp θ X) (h : C.LongOcc θ X P u S) {v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (hr : r ∈ C.Root) (hv : C.IsCompl r u v) (T : C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') :
    ∃ δ ρ, v' = δ ++ (List.replicate (C.τ + 1) (winv C.inv r)).flatten ++ ρ ∧
      D₂ ++ δ = (List.replicate C.S (winv C.inv r)).flatten := by
  obtain ⟨b, hb, hfb, hθb⟩ := h.2.2
  have hsemi := H.semi P u S b h.1 h.2.1 hb hfb hθb
  replace hsemi := budget_le (C.semiDepth_ge θ) hsemi
  have := (by ring : (4 * C.S + 3 * C.τ + 4) * b.length =
      4 * (C.S * b.length) + 3 * (C.τ * b.length) + 4 * b.length)
  have hθ := H.θ_low
  have hbl := (hC.root_primitive b hb).length_pos
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, -, -, -⟩ := lin_S C.S C.τ b.length
  have hθb' : (C.τ + 1) * b.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hθb
  have hal : r.length = b.length := hC.root_length_eq hb hr hfb (RankCtx.IsCompl.fracPower hv) hθb'
  have hc₀ := hC.root_inv r hr
  have hc₀l : (winv C.inv r).length = r.length := winv_length _ _
  have hc₀pos : 0 < (winv C.inv r).length := by rw [hc₀l, hal]; exact hbl
  have hvb : v <+: (List.replicate C.n (winv C.inv r)).flatten := ⟨_, hv.append_winv⟩
  have hlen := hv.length
  rw [hal] at hlen
  have iD₂ : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have hD₂ : D₂.length < C.S * (winv C.inv r).length :=
    hC.runs T.side_D₂ hc₀ ⟨C.n, iD₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  have hcost := hC.cost_remainder hr hv T
  have hvl := T.length_v
  rw [hal] at hcost
  exact pow_split (m₁ := C.S) (m₂ := C.τ + 1) hc₀pos
    (show D₂ ++ v' ++ (E₁ ++ winv C.inv u) = (List.replicate C.n (winv C.inv r)).flatten by
      rw [← hv.append_winv, T.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hD₂) (by rw [hc₀l, hal]; omega)

theorem Axioms.split_right (hC : C.Axioms) {θ : ℕ} {X P u S r : List α}
    (H : C.WordHyp θ X) (h : C.LongOcc θ X P u S) {v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (hr : r ∈ C.Root) (hv : C.IsCompl r u v) (T : C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') :
    ∃ ρ δ, v' = ρ ++ (List.replicate (C.τ + 1) (winv C.inv (r.rotate u.length))).flatten ++ δ ∧
      δ ++ E₁ = (List.replicate C.S (winv C.inv (r.rotate u.length))).flatten := by
  obtain ⟨b, hb, hfb, hθb⟩ := h.2.2
  have hsemi := H.semi P u S b h.1 h.2.1 hb hfb hθb
  replace hsemi := budget_le (C.semiDepth_ge θ) hsemi
  have := (by ring : (4 * C.S + 3 * C.τ + 4) * b.length =
      4 * (C.S * b.length) + 3 * (C.τ * b.length) + 4 * b.length)
  have hθ := H.θ_low
  have hbl := (hC.root_primitive b hb).length_pos
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, -, -, -⟩ := lin_S C.S C.τ b.length
  have hθb' : (C.τ + 1) * b.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hθb
  have hal : r.length = b.length := hC.root_length_eq hb hr hfb (RankCtx.IsCompl.fracPower hv) hθb'
  have halpos : 0 < r.length := by rw [hal]; exact hbl
  obtain ⟨w₀, -, hrp⟩ := hv.rotate_pow halpos
  have hc : winv C.inv (r.rotate u.length) ∈ C.Root := hC.root_inv _ (hC.root_rotate r hr _)
  have hcl : (winv C.inv (r.rotate u.length)).length = b.length := by
    rw [winv_length, List.length_rotate, hal]
  have hcpos : 0 < (winv C.inv (r.rotate u.length)).length := by rw [hcl]; exact hbl
  have iE₁ : E₁ <:+: (List.replicate C.n (winv C.inv (r.rotate u.length))).flatten := by
    rw [← hrp]
    exact ⟨winv C.inv u ++ D₂ ++ v', [], by simp [T.hv, List.append_assoc]⟩
  have hE₁ : E₁.length < C.S * (winv C.inv (r.rotate u.length)).length :=
    hC.runs T.side_E₁ hc ⟨C.n, iE₁⟩ ⟨[], [], by simp⟩
  have hcost := hC.cost_remainder hr hv T
  have hlen := hv.length
  have hvl := T.length_v
  rw [hal] at hcost hlen
  rw [hcl] at hE₁
  exact pow_split_right (m₁ := C.S) (m₂ := C.τ + 1) hcpos
    (show (winv C.inv u ++ D₂) ++ v' ++ E₁ =
        (List.replicate C.n (winv C.inv (r.rotate u.length))).flatten by
      rw [← hrp, T.hv]
      simp [List.append_assoc])
    (by rw [hcl]; omega) (by rw [hcl]; omega)

theorem TieData.point_left (hC : C.Axioms) {θ : ℕ} {lam m : ℕ → ℕ} {A B : List α}
    (HA : C.WordHyp θ A) (HB : C.WordHyp θ B) {ℓ ℓ' : ℕ} {r r' : List α} {p p' : ℤ}
    {NU NV : ℕ} (hd : C.TieData θ lam m A ℓ r p NU NV)
    (hdB : C.TieData θ lam m B ℓ' r' p' NU NV)
    (hpos : ∃ P u S u₂ S₂ y z z₂ b, C.LongOcc θ A P u S ∧ P.length = ℓ ∧
      C.LongOcc θ B P u₂ S₂ ∧ P.length = ℓ' ∧ u = y ++ z ∧ u₂ = y ++ z₂ ∧ b ∈ C.Root ∧
      FracPower b u ∧ (C.τ + 1) * b.length ≤ y.length)
    (hres : ∀ LU LV LU' LV', ((TState.ofWord C θ A).sys C).MarkL lam m ℓ NU NV LU LV →
      ((TState.ofWord C θ B).sys C).MarkL lam m ℓ' NU NV LU' LV' → LU' = LU ∧ LV' = LV) :
    r' = r ∧ p' = p := by
  obtain ⟨P₁, u₁, S₁, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, P', S', LU, LV, hlong, hP,
    hr, hv, T, hL, hR, hM, hmark, hp⟩ := hd
  obtain ⟨P, u, S, u₂, S₂, y, z, z₂, b, hlong₀, hP₀, hlong₂, hP₂, hu, hu₂, hb, hfb, hyb⟩ := hpos
  obtain ⟨e1, e2, e3⟩ := C.maxOcc_eq_of_start hlong₀.1 hlong.1 hlong₀.2.1 hlong.2.1
    (by rw [hP, hP₀])
  rw [e2] at hu hfb
  subst P S
  obtain ⟨Pb, ub, Sb, vb, Lb, Db₁, Db₂, Db₃, vb', Eb₁, Eb₂, Eb₃, Rb', xb, wb, Pb', Sb', LUb, LVb,
    hlongB, hPb, hr', hvB, Tb, hLb, hRb, hMb, hmarkB, hp'⟩ := hdB
  obtain ⟨f1, f2, f3⟩ := C.maxOcc_eq_of_start hlong₂.1 hlongB.1 hlong₂.2.1 hlongB.2.1
    (by rw [hPb, hP₂])
  subst Pb ub Sb
  have hbl := (hC.root_primitive b hb).length_pos
  have hyu : y <:+: u₁ := ⟨[], z, by rw [hu]; simp⟩
  have hfy : FracPower b y := by obtain ⟨N, hN⟩ := hfb; exact ⟨N, hyu.trans hN⟩
  have hfyr : FracPower r y := by
    obtain ⟨N, hN⟩ := IsCompl.fracPower hv; exact ⟨N, hyu.trans hN⟩
  have hyu₂ : y <:+: u₂ := ⟨[], z₂, by rw [hu₂]; simp⟩
  have hfyr' : FracPower r' y := by
    obtain ⟨N, hN⟩ := IsCompl.fracPower hvB; exact ⟨N, hyu₂.trans hN⟩
  have hal : r.length = b.length := hC.root_length_eq hb hr hfy hfyr hyb
  have hal' : r'.length = b.length := hC.root_length_eq hb hr' hfy hfyr' hyb
  have hrr : r' = r := by
    obtain ⟨w, hw, -⟩ := hv
    obtain ⟨w₂, hw₂, -⟩ := hvB
    refine prefix_root_eq (p := y) (r := z ++ w) (r' := z₂ ++ w₂)
      (by rw [← hw, hu]; simp) (by rw [← hw₂, hu₂]; simp) (by rw [hal, hal']) ?_
    rw [hal]
    have : b.length ≤ (C.τ + 1) * b.length := Nat.le_mul_of_pos_left _ (by omega)
    omega
  subst hrr
  refine ⟨rfl, ?_⟩
  obtain ⟨δ, ρ, hv's, hδ⟩ := hC.split_left HA hlong hr hv T
  obtain ⟨δb, ρb, hvbs, hδb⟩ := hC.split_left HB hlongB hr' hvB Tb
  obtain ⟨-, hl⟩ := hC.hat_anchor_left (hC.root_inv _ hr') T Tb hL hv's hδ hM hLb hvbs hδb hMb
  obtain ⟨eLU, eLV⟩ := hres LU LV LUb LVb hmark hmarkB
  rw [hp, hp', eLU, eLV]
  have hlz : (x₁.length : ℤ) + Db₂.length = xb.length + D₂.length := by exact_mod_cast hl
  linarith

theorem TieData.point_right (hC : C.Axioms) {θ : ℕ} {lam m : ℕ → ℕ} {A B : List α}
    (HA : C.WordHyp θ A) (HB : C.WordHyp θ B) {ℓ ℓ' : ℕ} {r r' : List α} {p p' : ℤ}
    {NU NV : ℕ} (hd : C.TieData θ lam m A ℓ r p NU NV)
    (hdB : C.TieData θ lam m B ℓ' r' p' NU NV)
    (hpos : ∃ P u S P₂ u₂ y z z₂ b, C.LongOcc θ A P u S ∧ P.length = ℓ ∧
      C.LongOcc θ B P₂ u₂ S ∧ P₂.length = ℓ' ∧ u = z ++ y ∧ u₂ = z₂ ++ y ∧ b ∈ C.Root ∧
      FracPower b u ∧ (C.τ + 1) * b.length ≤ y.length)
    (hres : ∀ RU RV RU' RV', ((TState.ofWord C θ A).sys C).MarkR lam m ℓ NU NV RU RV →
      ((TState.ofWord C θ B).sys C).MarkR lam m ℓ' NU NV RU' RV' → RU' = RU ∧ RV' = RV) :
    ∃ k : ℕ, C.rel r' = (C.rel r).rotate k ∧ p' + 2 * k = p + 2 * (C.rel r).length := by
  obtain ⟨P₁, u₁, S₁, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, P', S', LU, LV, hlong, hP,
    hr, hv, T, hL, hR, hM, hmark, hp⟩ := hd
  obtain ⟨P, u, S, P₂, u₂, y, z, z₂, b, hlong₀, hP₀, hlong₂, hP₂, hu, hu₂, hb, hfb, hyb⟩ := hpos
  obtain ⟨e1, e2, e3⟩ := C.maxOcc_eq_of_start hlong₀.1 hlong.1 hlong₀.2.1 hlong.2.1
    (by rw [hP, hP₀])
  rw [e2] at hu hfb
  subst P S
  obtain ⟨Pb, ub, Sb, vb, Lb, Db₁, Db₂, Db₃, vb', Eb₁, Eb₂, Eb₃, Rb', xb, wb, Pb', Sb', LUb, LVb,
    hlongB, hPb, hr', hvB, Tb, hLb, hRb, hMb, hmarkB, hp'⟩ := hdB
  obtain ⟨f1, f2, f3⟩ := C.maxOcc_eq_of_start hlong₂.1 hlongB.1 hlong₂.2.1 hlongB.2.1
    (by rw [hPb, hP₂])
  subst Pb ub Sb
  have hbl := (hC.root_primitive b hb).length_pos
  have hyu : y <:+: u₁ := ⟨z, [], by rw [hu]; simp⟩
  have hfy : FracPower b y := by obtain ⟨N, hN⟩ := hfb; exact ⟨N, hyu.trans hN⟩
  have hfyr : FracPower r y := by
    obtain ⟨N, hN⟩ := IsCompl.fracPower hv; exact ⟨N, hyu.trans hN⟩
  have hyu₂ : y <:+: u₂ := ⟨z₂, [], by rw [hu₂]; simp⟩
  have hfyr' : FracPower r' y := by
    obtain ⟨N, hN⟩ := IsCompl.fracPower hvB; exact ⟨N, hyu₂.trans hN⟩
  have hal : r.length = b.length := hC.root_length_eq hb hr hfy hfyr hyb
  have hal' : r'.length = b.length := hC.root_length_eq hb hr' hfy hfyr' hyb
  have halpos : 0 < r.length := by rw [hal]; exact hbl
  have halpos' : 0 < r'.length := by rw [hal']; exact hbl
  obtain ⟨w, hw, -⟩ := hv.rotate_pow halpos
  obtain ⟨w₂, hw₂, -⟩ := hvB.rotate_pow halpos'
  have hqq : r'.rotate u₂.length = r.rotate u₁.length := by
    refine suffix_root_eq (p := y) (r := w ++ z) (r' := w₂ ++ z₂)
      (by rw [hw, hu]; simp) (by rw [hw₂, hu₂]; simp)
      (by rw [List.length_rotate, List.length_rotate, hal, hal']) ?_
    rw [List.length_rotate, hal]
    have : b.length ≤ (C.τ + 1) * b.length := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨ρ, δ, hv's, hδ⟩ := hC.split_right HA hlong hr hv T
  obtain ⟨ρb, δb, hvbs, hδb⟩ := hC.split_right HB hlongB hr' hvB Tb
  rw [hqq] at hvbs hδb
  obtain ⟨-, hl⟩ := hC.hat_anchor_right (hC.root_inv _ (hC.root_rotate r hr _)) T Tb hR hv's hδ
    hM hRb hvbs hδb hMb
  have hY := HA.sysAx hC
  have hYB := HB.sysAx hC
  have hℓ : ℓ ∈ (TState.ofWord C θ A).labels := by
    rw [← hP]; exact (TState.ofWord_occ_of_long hC HA hlong).1
  have hℓ' : ℓ' ∈ (TState.ofWord C θ B).labels := by
    rw [← hPb]; exact (TState.ofWord_occ_of_long hC HB hlongB).1
  obtain ⟨RU, RV, zU₀, zV₀, B₀, B₀', hmR, sU₀, sV₀, eU, eV⟩ := hY.markR_of_markL hℓ hmark
  obtain ⟨RUb, RVb, zUb, zVb, Bb, Bb', hmRb, sUb, sVb, eUb, eVb⟩ := hYB.markR_of_markL hℓ' hmarkB
  have zu : zU₀ = u₁ := C.side_nil_eq hC HA hlong (by rw [hP]; exact sU₀)
  have zub : zUb = u₂ := C.side_nil_eq hC HB hlongB (by rw [hPb]; exact sUb)
  have hh : C.HatOcc P₁ u₁ S₁ P' (x₁ ++ v' ++ w₁) S' :=
    ⟨r, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, hr, hv, T, hL, hR, rfl, hM⟩
  have hhb : C.HatOcc P₂ u₂ S₁ Pb' (xb ++ vb' ++ wb) Sb' :=
    ⟨r', vb, Lb, Db₁, Db₂, Db₃, vb', Eb₁, Eb₂, Eb₃, Rb', xb, wb, hr', hvB, Tb, hLb, hRb, rfl, hMb⟩
  have zv : zV₀ = x₁ ++ v' ++ w₁ := C.side_self_eq hC HA hlong hh (by rw [hP]; exact sV₀)
  have zvb : zVb = xb ++ vb' ++ wb := C.side_self_eq hC HB hlongB hhb (by rw [hPb]; exact sVb)
  obtain ⟨eRU, eRV⟩ := hres RU RV RUb RVb hmR hmRb
  rw [zu] at eU
  rw [zub, eRU] at eUb
  rw [zv] at eV
  rw [zvb, eRV] at eVb
  have hlen := hv.length
  have hlenb := hvB.length
  have hvl := T.length_v
  have hvlb := Tb.length_v
  simp only [List.length_append] at eV eVb
  have hv0 := hv
  have hvB0 := hvB
  obtain ⟨w', hw', -⟩ := hv0
  obtain ⟨w₂', hw₂', -⟩ := hvB0
  refine ⟨u₁.length + w₂'.length, ?_, ?_⟩
  ·
    show (List.replicate C.n r').flatten =
      ((List.replicate C.n r).flatten).rotate (u₁.length + w₂'.length)
    rw [← List.rotate_rotate, ← hw', List.rotate_append_length_eq, ← pow_rotate_prefix halpos hw',
      ← hqq, pow_rotate_prefix halpos' hw₂', List.rotate_append_length_eq, hw₂']
  · have hw₂l := congrArg List.length hw₂'
    simp only [List.length_append, length_flatten_replicate] at hw₂l
    rw [RankCtx.rel_length, hp, hp']
    rw [hal'] at hw₂l hlenb
    rw [hal] at hlen ⊢
    have z1 : (LU : ℤ) + RU = u₁.length + NU := by exact_mod_cast eU
    have z2 : (LUb : ℤ) + RU = u₂.length + NU := by exact_mod_cast eUb
    have z3 : (LV : ℤ) + RV = x₁.length + v'.length + w₁.length + NV := by exact_mod_cast eV
    have z4 : (LVb : ℤ) + RV = xb.length + vb'.length + wb.length + NV := by exact_mod_cast eVb
    have z5 : (u₁.length : ℤ) + v.length = C.n * b.length := by exact_mod_cast hlen
    have z6 : (u₂.length : ℤ) + vb.length = C.n * b.length := by exact_mod_cast hlenb
    have z7 : (v.length : ℤ) = D₂.length + v'.length + E₁.length := by exact_mod_cast hvl
    have z8 : (vb.length : ℤ) = Db₂.length + vb'.length + Eb₁.length := by exact_mod_cast hvlb
    have zBase : (w₁.length : ℤ) + Eb₁.length = wb.length + E₁.length := by exact_mod_cast hl
    have zMid : (u₂.length : ℤ) + w₂'.length = C.n * b.length := by exact_mod_cast hw₂l
    push_cast
    linarith

theorem TieData.point_turned (hC : C.Axioms) {θ : ℕ} {lam m : ℕ → ℕ} {A B : List α}
    (HA : C.WordHyp θ A) (HB : C.WordHyp θ B) {ℓ ℓ' : ℕ} {r r' : List α} {p p' : ℤ}
    {NU NV : ℕ} (hd : C.TieData θ lam m A ℓ r p NU NV)
    (hdB : C.TieData θ lam m B ℓ' r' p' NV NU)
    (hpos : ∃ P u S Pg g Sg, C.LongOcc θ A P u S ∧ P.length = ℓ ∧ C.HatOcc P u S Pg g Sg ∧
      B = Pg ++ g ++ Sg ∧ Pg.length = ℓ')
    (hres : ∀ LU LV LU' LV', ((TState.ofWord C θ A).sys C).MarkL lam m ℓ NU NV LU LV →
      ((TState.ofWord C θ B).sys C).MarkL lam m ℓ' NV NU LU' LV' → LU' = LV ∧ LV' = LU) :
    ∃ k : ℕ, C.rel r' = (winv C.inv (C.rel r)).rotate k ∧
      p' + 2 * k = -p + 2 * (C.rel r).length := by
  have K : TC.Std C := ⟨hC, HA.S_pos, HA.S_le, HA.τ_le⟩
  obtain ⟨P₁, u₁, S₁, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, P', S', LU, LV, hlong, hP,
    hr, hv, T, hL, hR, hM, hmark, hp⟩ := hd
  obtain ⟨P, u, S, Pg, g, Sg, hlong₀, hP₀, hh, hB, hPg⟩ := hpos
  obtain ⟨e1, e2, e3⟩ := C.maxOcc_eq_of_start hlong₀.1 hlong.1 hlong₀.2.1 hlong.2.1
    (by rw [hP, hP₀])
  subst P u S
  obtain ⟨a₂, v₂, L'₂, D₁₂, D₂₂, D₃₂, v'₂, E₁₂, E₂₂, E₃₂, R'₂, x₁₂, w₁₂, ha₂, hv₂, T₂, hL₂, hR₂,
    hg, hMg⟩ := hh
  have ha₂r : a₂ = r := C.root_eq_of_compl hC HA hlong hr ha₂ hv hv₂
  subst a₂
  rw [hg] at hMg
  obtain ⟨hvv, hPP, -⟩ := hC.hatDec_unique HA hlong hr hv T hL hM hv₂ T₂ hL₂ hMg
  subst v₂
  have hY : C.can (P₁ ++ v ++ S₁) = P' ++ (x₁ ++ v' ++ w₁) ++ S' := by
    rw [T.hres]
    calc L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
          simp [List.append_assoc]
      _ = P' ++ (x₁ ++ v' ++ w₁) ++ S' := by rw [hL, hR]; simp [List.append_assoc]
  have hY₂ : C.can (P₁ ++ v ++ S₁) = Pg ++ g ++ Sg := by
    rw [T₂.hres, hg]
    calc L'₂ ++ D₃₂ ++ v'₂ ++ E₃₂ ++ R'₂ = (L'₂ ++ D₃₂) ++ v'₂ ++ (E₃₂ ++ R'₂) := by
          simp [List.append_assoc]
      _ = Pg ++ (x₁₂ ++ v'₂ ++ w₁₂) ++ Sg := by rw [hL₂, hR₂]; simp [List.append_assoc]
  have hBe : B = P' ++ (x₁ ++ v' ++ w₁) ++ S' := by rw [hB, ← hY₂, hY]
  obtain ⟨Pb, ub, Sb, vb, Lb, Db₁, Db₂, Db₃, vb', Eb₁, Eb₂, Eb₃, Rb', xb, wb, Pb', Sb', LUb, LVb,
    hlongB, hPb, hr', hvB, Tb, hLb, hRb, hMb, hmarkB, hp'⟩ := hdB
  obtain ⟨f1, f2, f3⟩ := C.maxOcc_eq_of_start hlongB.1 hBe hlongB.2.1 hM
    (by rw [hPb, ← hPg, hPP])
  subst Pb ub Sb
  obtain ⟨b, hb, hfb, hθb⟩ := hlong.2.2
  have hsemi := HA.semi P₁ u₁ S₁ b hlong.1 hlong.2.1 hb hfb hθb
  replace hsemi := budget_le (C.semiDepth_ge θ) hsemi
  have := (by ring : (4 * C.S + 3 * C.τ + 4) * b.length =
      4 * (C.S * b.length) + 3 * (C.τ * b.length) + 4 * b.length)
  have hθ := HA.θ_low
  have hbl := (hC.root_primitive b hb).length_pos
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, -, -, -⟩ := lin_S C.S C.τ b.length
  have hθb2 : (2 * C.S + 3 * C.τ + 3) * b.length ≤ θ * b.length := Nat.mul_le_mul_right _ hθ
  have e23 : (2 * C.S + 3 * C.τ + 3) * b.length =
      2 * (C.S * b.length) + 3 * (C.τ * b.length) + 3 * b.length := by ring
  have e21 : (2 * C.S + C.τ + 1) * b.length = 2 * (C.S * b.length) + C.τ * b.length +
      b.length := by ring
  have e22 : (2 * C.S + C.τ + 2) * b.length = 2 * (C.S * b.length) + C.τ * b.length +
      2 * b.length := by ring
  have e32 : (3 * C.S + C.τ + 2) * b.length = 3 * (C.S * b.length) + C.τ * b.length +
      2 * b.length := by ring
  have hA : P₁ ++ u₁ ++ S₁ ∈ C.Can := by rw [← hlong.1]; exact HA.can
  have hhat : C.HatOcc P₁ u₁ S₁ P' (x₁ ++ v' ++ w₁) S' :=
    ⟨r, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, hr, hv, T, hL, hR, rfl, hM⟩
  obtain ⟨b', hb', hfb', hθb'⟩ := hlongB.2.2
  have hsemiB := HB.semi P' (x₁ ++ v' ++ w₁) S' b' hlongB.1 hlongB.2.1 hb' hfb' hθb'
  replace hsemiB := budget_le (C.semiDepth_ge θ) hsemiB
  have hb'l : b'.length = b.length :=
    TC.hatOcc_root_len hC hb hfb (by omega) (by omega) hhat hb' hfb'
  rw [hb'l] at hsemiB
  obtain ⟨-, -, -, hoff, t, ht, htp, hroot⟩ := TC.double_hat_off K hA hlong.2.1 hb hfb
    (by omega) (by omega) (by omega) hr hv T hL hR rfl hM hr' hvB Tb hLb hRb rfl hMb
  obtain ⟨eLU, eLV⟩ := hres LU LV LUb LVb hmark hmarkB
  have hal : r.length = b.length := hC.root_length_eq hb hr hfb (IsCompl.fracPower hv) (by omega)
  have hc₀l : (winv C.inv r).length = r.length := winv_length _ _
  have hc₀pos : 0 < (winv C.inv r).length := by rw [hc₀l, hal]; exact hbl
  have hnS : C.S + C.S ≤ C.n := by
    have h1 : (C.S + C.S) * b.length ≤ C.n * b.length := by
      have : (C.S + C.S) * b.length = 2 * (C.S * b.length) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h1 hbl
  have htn : t <+: (List.replicate C.n (winv C.inv r)).flatten := by
    refine htp.trans ⟨(List.replicate (C.n - (C.S + C.S)) (winv C.inv r)).flatten, ?_⟩
    rw [← flatten_replicate_add]
    congr 2
    omega
  obtain ⟨s, hs⟩ := htn
  have hE := append_rotate_pow hc₀pos htp C.n
  rw [← hs, List.append_assoc] at hE
  have hE' := List.append_cancel_left hE
  refine ⟨t.length + (C.n - C.S) * (winv C.inv r).length, ?_, ?_⟩
  · show (List.replicate C.n r').flatten =
      (winv C.inv (List.replicate C.n r).flatten).rotate
        (t.length + (C.n - C.S) * (winv C.inv r).length)
    rw [winv_pow, Nat.add_comm, ← List.rotate_rotate, pow_rotate_mul, ← hs,
      List.rotate_append_length_eq, hroot, hE']
  · have htl := congrArg List.length ht
    simp only [List.length_append, length_flatten_replicate] at htl
    rw [hc₀l] at htl
    rw [RankCtx.rel_length, hp, hp', eLU, eLV]
    have hmul : ((C.n - C.S) * r.length : ℕ) + C.S * r.length = C.n * r.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    rw [hc₀l]
    have hoffz : (xb.length : ℤ) + D₂.length = x₁.length + Db₂.length := by exact_mod_cast hoff
    have htlz : (t.length : ℤ) + x₁.length = C.S * r.length + D₂.length := by exact_mod_cast htl
    have hmulz : (((C.n - C.S) * r.length : ℕ) : ℤ) + C.S * r.length = C.n * r.length := by
      exact_mod_cast hmul
    push_cast
    push_cast at hmulz
    linarith

end RankCtx

namespace RankR

variable {m n τ k : ℕ}

section Assembly

variable (T : TowerFull m n τ 0 (k : ℕ∞))

theorem type2WD_holds (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) : Type2WD T := by
  intro X H P u S r q q' hlong hq hq'
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  exact ⟨0, by rw [hC.hatOff_unique H hlong hq hq']; ring⟩

theorem wdAt_wordHyp (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) :
    ∀ X : Wd m, (ctxR T).WordHyp (5 * τ + 3) X → WDAt T X :=
  wdAt_of_type2WD T hτ hn (type2WD_holds T hτ hn)

theorem isReduced_replicate' (p : Fin m × Bool) (K : ℕ) :
    FreeGroup.IsReduced (List.replicate K p) := by
  induction K with
  | zero => exact FreeGroup.IsReduced.nil
  | succ K ih =>
    cases K with
    | zero => simp
    | succ K =>
      rw [List.replicate_succ, List.replicate_succ, FreeGroup.isReduced_cons_cons]
      exact ⟨fun _ => rfl, by rw [← List.replicate_succ]; exact ih⟩

theorem relDef_cycl {a : Wd m} (hk : 1 ≤ k) (ha : a ∈ (ctxR T).Root) :
    (List.replicate n a).flatten ∈ T.toTower.Cycl k ∧
      ∃ x : Wd m, (List.replicate n a).flatten = (List.replicate n x).flatten ∧ Primitive x ∧
        (k = 1 → 1 < x.length) := by
  rw [mem_root] at ha
  unfold relDef at ha
  by_cases h1 : k = 1
  · rw [ite_eq_right (by omega), ite_eq_left h1] at ha
    obtain ⟨x, e, hc, hp, hl, -⟩ := ha
    exact ⟨e ▸ hc, x, e, hp, fun _ => hl⟩
  · rw [ite_eq_right (by omega), ite_eq_right h1] at ha
    obtain ⟨x, e, hc, hp, -⟩ := ha
    exact ⟨e ▸ hc, x, e, hp, fun h => absurd h h1⟩

theorem ctxR_root_red (hn : 1 ≤ n) (hk : 1 ≤ k) {a : Wd m} (ha : a ∈ (ctxR T).Root) :
    L515.CycRed (ctxR T).inv a := by
  obtain ⟨hcyc, -⟩ := relDef_cycl T hk ha
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hred : FreeGroup.IsReduced ((List.replicate n a).flatten ++ (List.replicate n a).flatten) :=
    hcyc.1
  have e2 : (List.replicate n a).flatten ++ (List.replicate n a).flatten =
      (a ++ a) ++ (List.replicate (2 * n - 2) a).flatten := by
    rw [← flatten_replicate_add]
    have : n + n = 2 + (2 * n - 2) := by omega
    rw [this, flatten_replicate_add]
    simp
  rw [e2] at hred
  intro i x y hx hy hyx
  have hi1 : i + 1 < (a ++ a).length := by
    rcases Nat.lt_or_ge (i + 1) (a ++ a).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hy
      exact absurd hy (by simp)
  have hx' : ((a ++ a) ++ (List.replicate (2 * n - 2) a).flatten)[i]? = some x := by
    rw [List.getElem?_append_left (by omega)]; exact hx
  have hy' : ((a ++ a) ++ (List.replicate (2 * n - 2) a).flatten)[i + 1]? =
      some (S72.linv x) := by
    rw [List.getElem?_append_left hi1, hy, hyx]
    rfl
  exact S72.not_reduced_adj hx' hy' hred

theorem ctxR_root_len (hn : 1 ≤ n) (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) {a : Wd m}
    (ha : a ∈ (ctxR T).Root) : 1 < a.length := by
  obtain ⟨hcyc, x, e, hp, hl1⟩ := relDef_cycl T hk ha
  have hax : a = x := TowerGlue.flatten_replicate_inj hn e
  subst hax
  by_cases h1 : k = 1
  · exact hl1 h1
  by_contra hcon
  have hpos : 0 < a.length := by
    rcases Nat.eq_zero_or_pos a.length with h0 | h0
    · exfalso
      have ha0 : a = [] := List.length_eq_zero_iff.mp h0
      have := hp [] 2 (by rw [ha0]; simp)
      omega
    · exact h0
  obtain ⟨c, rfl⟩ : ∃ c, a = [c] := by
    match a, hpos, hcon with
    | [c], _, _ => exact ⟨c, rfl⟩
    | [], h, _ => simp at h
    | _ :: _ :: _, _, h => simp at h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨-, -, A₁, K, hK, hA₁, hEq, hnot⟩ := hcyc
  have hlet : ∀ y ∈ A₁, y = c := by
    intro y hy
    have hy' : y ∈ (List.replicate K A₁).flatten := by
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      rw [List.replicate_succ, List.flatten_cons]
      exact List.mem_append_left _ hy
    rw [← hEq, List.flatten_replicate_singleton] at hy'
    exact List.eq_of_mem_replicate hy'
  have hA1l : A₁.length = 1 := by
    rcases Nat.lt_trichotomy A₁.length 1 with h | h | h
    · exfalso
      have hA0 : A₁ = [] := List.length_eq_zero_iff.mp (by omega)
      have := hA₁ [] 2 (by rw [hA0]; simp)
      omega
    · exact h
    · exact absurd hA₁ (L515.not_primitive_of_letters h hlet)
  have hA₁c : A₁ = [c] := by
    match A₁, hA1l, hlet with
    | [d], _, hl => rw [hl d (by simp)]
    | [], h, _ => simp at h
    | _ :: _ :: _, h, _ => simp at h
  subst hA₁c
  apply hnot 1 (by omega)
  rw [(hT 1 (by omega)).1 rfl]
  refine ⟨[c], rfl, ?_, rfl⟩
  show FreeGroup.IsReduced (_ ++ _)
  rw [List.flatten_replicate_singleton, ← List.replicate_add]
  exact isReduced_replicate' c _

theorem tieRootsAt_rank2 (hn : 36 * τ + 14 ≤ n) (hodd : n % 2 = 1) (hk : 1 ≤ k)
    (hT : T.toTower.RelSpecUpTo k) (X : Wd m) : TieRootsAt T X :=
  tieRootsAt_of T (ctxR_tieRoots T hn hodd (fun _ ha => ctxR_root_len T (by omega) hk hT ha)
    (fun _ ha => ctxR_root_red T (by omega) hk ha)) X

theorem tieData_markL {X : Wd m} {ℓ : ℕ} {r : Wd m} {p : ℤ} {NU NV : ℕ}
    (hd : (ctxR T).TieData (5 * τ + 3) (thr n τ) mSeq X ℓ r p NU NV) :
    ∃ LU LV, ((TState.ofWord (ctxR T) (5 * τ + 3) X).sys (ctxR T)).MarkL (thr n τ) mSeq ℓ
      NU NV LU LV := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, LU, LV, _, _, _, _, _, _, _, _,
    hmark, _⟩ := hd
  exact ⟨LU, LV, hmark⟩

def PosDataAt (A B : Wd m) (u : ℕ) (e : ℕ ≃ ℕ) (Down : List ℕ) : Prop :=
  ∀ a ∈ (TState.ofWord (ctxR T) (5 * τ + 3) A).labels, a ∉ Down →
    if a = u then
      (∃ P w S Pg g Sg : Wd m, (ctxR T).LongOcc (5 * τ + 3) A P w S ∧ P.length = a ∧
        (ctxR T).HatOcc P w S Pg g Sg ∧ B = Pg ++ g ++ Sg ∧ Pg.length = e a) ∧
      (∀ NU NV LU LV NU' NV' LU' LV' : ℕ,
        ((TState.ofWord (ctxR T) (5 * τ + 3) A).sys (ctxR T)).MarkL (thr n τ) mSeq a
          NU NV LU LV →
        ((TState.ofWord (ctxR T) (5 * τ + 3) B).sys (ctxR T)).MarkL (thr n τ) mSeq (e a)
          NU' NV' LU' LV' →
        NU' = NV ∧ NV' = NU ∧ LU' = LV ∧ LV' = LU)
    else
      ((∃ (P w S w₂ S₂ y z z₂ b : Wd m), (ctxR T).LongOcc (5 * τ + 3) A P w S ∧ P.length = a ∧
          (ctxR T).LongOcc (5 * τ + 3) B P w₂ S₂ ∧ P.length = e a ∧ w = y ++ z ∧
          w₂ = y ++ z₂ ∧ b ∈ (ctxR T).Root ∧ FracPower b w ∧
          ((ctxR T).τ + 1) * b.length ≤ y.length) ∧
        (∀ NU NV LU LV NU' NV' LU' LV' : ℕ,
          ((TState.ofWord (ctxR T) (5 * τ + 3) A).sys (ctxR T)).MarkL (thr n τ) mSeq a
            NU NV LU LV →
          ((TState.ofWord (ctxR T) (5 * τ + 3) B).sys (ctxR T)).MarkL (thr n τ) mSeq (e a)
            NU' NV' LU' LV' →
          NU' = NU ∧ NV' = NV ∧ LU' = LU ∧ LV' = LV)) ∨
      ((∃ (P w S P₂ w₂ y z z₂ b : Wd m), (ctxR T).LongOcc (5 * τ + 3) A P w S ∧
          P.length = a ∧ (ctxR T).LongOcc (5 * τ + 3) B P₂ w₂ S ∧ P₂.length = e a ∧
          w = z ++ y ∧ w₂ = z₂ ++ y ∧ b ∈ (ctxR T).Root ∧ FracPower b w ∧
          ((ctxR T).τ + 1) * b.length ≤ y.length) ∧
        (∀ NU NV RU RV NU' NV' RU' RV' : ℕ,
          ((TState.ofWord (ctxR T) (5 * τ + 3) A).sys (ctxR T)).MarkR (thr n τ) mSeq a
            NU NV RU RV →
          ((TState.ofWord (ctxR T) (5 * τ + 3) B).sys (ctxR T)).MarkR (thr n τ) mSeq (e a)
            NU' NV' RU' RV' →
          NU' = NU ∧ NV' = NV ∧ RU' = RU ∧ RV' = RV))

theorem posAt_of_posData (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {A B : Wd m} {u : ℕ}
    {e : ℕ ≃ ℕ} {Down Up : List ℕ} (HA : (ctxR T).WordHyp (5 * τ + 3) A)
    (HB : (ctxR T).WordHyp (5 * τ + 3) B)
    (corr : (ctxR T).TurnCorr (5 * τ + 3) A B u e Down Up) (h : PosDataAt T A B u e Down) :
    PosAt T A B u e Down := by
  intro a ha haD
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨h1, -, -⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  have hea : e a ∈ (TState.ofWord (ctxR T) (5 * τ + 3) B).labels := by
    have h0 : e a ∈ ((TState.ofWord (ctxR T) (5 * τ + 3) A).labels.filter
        (fun x => decide (x ∉ Down))).map e :=
      List.mem_map_of_mem (by rw [List.mem_filter, decide_eq_true_eq]; exact ⟨ha, haD⟩)
    rw [corr.labels, List.mem_filter] at h0
    exact h0.1
  obtain ⟨r, p, NU, NV, hd⟩ := (ctxR T).tieData_exists hC HA (by rw [ctxR_n]; exact h1) ha
  obtain ⟨r', p', NU', NV', hdB⟩ := (ctxR T).tieData_exists hC HB (by rw [ctxR_n]; exact h1) hea
  obtain ⟨LU, LV, hm⟩ := tieData_markL T hd
  obtain ⟨LU', LV', hm'⟩ := tieData_markL T hdB
  have hY := HA.sysAx hC
  have hYB := HB.sysAx hC
  refine ⟨r, r', p, p', NU, NV, NU', NV', hd, hdB, ?_⟩
  have hda := h a ha haD
  by_cases hau : a = u
  · simp only [hau, ↓reduceIte] at hda ⊢
    subst hau
    obtain ⟨hpos, hres⟩ := hda
    obtain ⟨e1, e2, -, -⟩ := hres NU NV LU LV NU' NV' LU' LV' hm hm'
    subst e1 e2
    refine ⟨rfl, rfl, fun _ => ?_⟩
    obtain ⟨k, hk1, hk2⟩ := hd.point_turned hC HA HB hdB hpos (fun LU₁ LV₁ LU₁' LV₁' h₁ h₂ => by
      obtain ⟨-, -, f1, f2⟩ := hres _ _ LU₁ LV₁ _ _ LU₁' LV₁' h₁ h₂
      exact ⟨f1, f2⟩)
    exact ⟨k, 1, hk1, by rw [hk2]; ring⟩
  · simp only [hau, ↓reduceIte] at hda ⊢
    rcases hda with ⟨hpos, hres⟩ | ⟨hpos, hres⟩
    · obtain ⟨e1, e2, -, -⟩ := hres NU NV LU LV NU' NV' LU' LV' hm hm'
      subst e1 e2
      refine ⟨rfl, rfl, fun _ => ?_⟩
      obtain ⟨hrr, hpp⟩ := hd.point_left hC HA HB hdB hpos
        (fun LU₁ LV₁ LU₁' LV₁' h₁ h₂ => by
          obtain ⟨-, -, f1, f2⟩ := hres _ _ LU₁ LV₁ _ _ LU₁' LV₁' h₁ h₂
          exact ⟨f1, f2⟩)
      exact ⟨0, 0, by rw [hrr, List.rotate_zero], by rw [hpp]; ring⟩
    · have ha' : a ∈ ((TState.ofWord (ctxR T) (5 * τ + 3) A).sys (ctxR T)).labels := ha
      have hea' : e a ∈ ((TState.ofWord (ctxR T) (5 * τ + 3) B).sys (ctxR T)).labels := hea
      obtain ⟨RU, RV, -, -, -, -, hmR, -⟩ := hY.markR_of_markL ha' hm
      obtain ⟨RU', RV', -, -, -, -, hmR', -⟩ := hYB.markR_of_markL hea' hm'
      obtain ⟨e1, e2, -, -⟩ := hres NU NV RU RV NU' NV' RU' RV' hmR hmR'
      subst e1 e2
      refine ⟨rfl, rfl, fun _ => ?_⟩
      obtain ⟨k, hk1, hk2⟩ := hd.point_right hC HA HB hdB hpos
        (fun RU₁ RV₁ RU₁' RV₁' h₁ h₂ => by
          obtain ⟨-, -, f1, f2⟩ := hres _ _ RU₁ RV₁ _ _ RU₁' RV₁' h₁ h₂
          exact ⟨f1, f2⟩)
      exact ⟨k, 1, hk1, by rw [hk2]; ring⟩

def NoTie : Prop :=
  ∀ X : Wd m, (ctxR T).WordHyp (5 * τ + 3) X → ∀ (ℓ : ℕ) (r : Wd m) (p : ℤ) (N : ℕ),
    ¬ (ctxR T).TieData (5 * τ + 3) (thr n τ) mSeq X ℓ r p N N

theorem tieRootsAt_all (hn : 36 * τ + 14 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo k) (h1 : k = 0 → NoTie T) :
    ∀ X : Wd m, (ctxR T).WordHyp (5 * τ + 3) X → TieRootsAt T X := by
  intro X HX
  by_cases hk : 1 ≤ k
  · exact tieRootsAt_rank2 T hn hodd hk hT X
  · intro ℓ r p N hd
    exact absurd hd (h1 (by omega) X HX ℓ r p N)

def TieCorrEx (tieW : Wd m → ℕ → Bool) : Prop :=
  ∀ A B : Wd m, (ctxR T).WordHyp (5 * τ + 3) A → (ctxR T).WordHyp (5 * τ + 3) B →
    (ctxR T).TurnStep A B → ∃ u e Down Up, (ctxR T).TurnCorr (5 * τ + 3) A B u e Down Up ∧
      ∀ a ∈ (TState.ofWord (ctxR T) (5 * τ + 3) A).labels, a ∉ Down →
        tieW B (e a) = (if a = u then !tieW A a else tieW A a)

theorem prop520_mu2_ex (tieW : Wd m → ℕ → Bool) (hτ : 4 ≤ τ) (hn : 34 * τ + 14 ≤ n)
    (tie_corr : TieCorrEx T tieW) {A B : Wd m} {q : ℚ}
    (hA : A ∈ S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5)))
    (hB : B ∈ S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5)))
    (ht : turnR (ctxR T) A B q) (hq : (τ : ℚ) + 1 ≤ q) : canRw T tieW A = canRw T tieW B := by
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have HA := wordHyp_of_bounded T (by omega) (by linarith) hA
  have HB := wordHyp_of_bounded T (by omega) (by linarith) hB
  obtain ⟨L, u, R, a, v, t, -, rfl⟩ := ht
  have hal : (0 : ℚ) < a.length := by exact_mod_cast S47.root_pos hC t.root
  have hv : (ctxR T).IsCompl a u v := by
    rcases t.compl with h | h
    · exact h
    · exfalso
      have hb := hA.2 a t.root u ⟨L, R, t.hA.symm⟩ h.fracPower
      have hl : u.length = n * a.length + v.length := h.length
      have hl' : (u.length : ℚ) = n * a.length + v.length := by exact_mod_cast hl
      have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
      have v0 : (0 : ℚ) ≤ v.length := Nat.cast_nonneg _
      nlinarith
  have hl : (τ + 1) * a.length ≤ u.length := by
    rw [le_div_iff₀ hal] at hq
    exact_mod_cast hq
  have hst : (ctxR T).TurnStep A _ := ⟨L, u, R, a, v, t.hA, t.max, t.root, hv, hl, t.hB⟩
  obtain ⟨h1, h2, h3⟩ := thr_ok hτ (by omega : 32 * τ + 14 ≤ n)
  obtain ⟨u', e, Down, Up, corr, htie⟩ := tie_corr A _ HA HB hst
  exact RankCtx.prop_5_20_word hC HA HB h1 h2 h3 corr htie

def TieCorrDataEx : Prop :=
  ∀ A B : Wd m, (ctxR T).WordHyp (5 * τ + 3) A → (ctxR T).WordHyp (5 * τ + 3) B →
    (ctxR T).TurnStep A B → ∃ u e Down Up, (ctxR T).TurnCorr (5 * τ + 3) A B u e Down Up ∧
      PosDataAt T A B u e Down

theorem tieCorrEx_tieCR (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo k) (h1 : k = 0 → NoTie T) (hP : TieCorrDataEx T) :
    TieCorrEx T (tieCR T) := by
  intro A B HA HB hst
  obtain ⟨u, e, Down, Up, corr, hd⟩ := hP A B HA HB hst
  exact ⟨u, e, Down, Up, corr, tieCR_corr_at T hτ hn hodd (tieRootsAt_all T hn hodd hT h1 A HA)
    (wdAt_wordHyp T hτ hn A HA) (wdAt_wordHyp T hτ hn B HB)
    (posAt_of_posData T hτ hn HA HB corr hd)⟩

end Assembly

end RankR

end BurnsideOdd
