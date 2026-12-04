(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Relation.Equivalence.
From JW Require Import Relation.Induced.
From JW Require Import Relation.Induction.
From JW Require Import Relation.Reflexive.
From JW Require Import Relation.Symmetric.
From JW Require Import Relation.Transitive.
From JW Require Import Relation.WF.
From JW Require Import Tactic.EX_FALSO_QUODLIBET.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Base.Comparison.
From JW Require Import Types.Collection.List.
From JW Require Import Types.Collection.Map.
From JW Require Import Types.Collection.Menge.
From JW Require Import Types.Former.Assert.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Former.Product.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Container.
From JW Require Import Types.Typeclass.Ordered.
From JW Require Import Types.Typeclass.Sized.

Local Open Scope jw_container_scope.

(* A graph is a set of vertices and the edges between them. *)
Module Graph. (* Graph *)

(* A graph whose edges have a direction: an edge from [u] to [v] is not one
 * from [v] to [u].
 *)
Module Directed. (* Graph.Directed *)

(* Graph.Directed.T *)
(* [forall {K : Type}, (K -> K -> Comparison) -> Type] *)
Definition T := fun {K : Type} (compare : K -> K -> Comparison) .
  Map.Sorted compare (Menge.Sorted compare).

Abbreviation Directed := T.

(* The graph with no vertex. *)
(* Graph.Directed.empty *)
(* [forall {K : Type} (compare : K -> K -> Comparison), Directed compare] *)
Definition empty := fun {K : Type} (compare : K -> K -> Comparison) .
  @Map.Sorted.empty K compare (Menge.Sorted compare).

(* The successors of [u], the ends of the edges from it; the empty set where
 * [u] is not a vertex.
 *)
(* Graph.Directed.successors *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   K -> Directed compare -> Menge.Sorted compare]
 *)
Definition successors := fun {K : Type} {compare : K -> K -> Comparison} (u : K)
                          (g : Directed compare) .
  Option.unwrap.or (Menge.Sorted.empty compare) (Map.Sorted.find u g).

Module insert. (* Graph.Directed.insert *)

(* [v] as a vertex, with its successors where it is one already. *)
(* Graph.Directed.insert.vertex *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> Directed compare -> Directed compare]
 *)
Definition vertex
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (g : Directed compare) .
  Map.Sorted.insert v (successors v g) g.

(* The edge from [u] to [v], both ends inserted as vertices, so that every
 * successor stays a vertex.
 *)
(* Graph.Directed.insert.edge *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> K -> Directed compare -> Directed compare]
 *)
Definition edge
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare) .
  Map.Sorted.insert u (Menge.Sorted.insert v (successors u (vertex v g))) (vertex v g).

End insert. (* Graph.Directed.insert *)

Module remove. (* Graph.Directed.remove *)

(* [v] and every edge from or to it. *)
(* Graph.Directed.remove.vertex *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> Directed compare -> Directed compare]
 *)
Definition vertex
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (g : Directed compare) .
  Map.Sorted.map (Menge.Sorted.remove v) (Map.Sorted.remove v g).

(* The edge from [u] to [v]; both stay vertices, and a [u] that is no vertex
 * is not made one.
 *)
(* Graph.Directed.remove.edge *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> K -> Directed compare -> Directed compare]
 *)
Definition edge
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare) .
  match Map.Sorted.find u g with
  | None   => g
  | Some s => Map.Sorted.insert u (Menge.Sorted.remove v s) g
  end.

End remove. (* Graph.Directed.remove *)

(* The vertices in increasing order. *)
(* Graph.Directed.vertices *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> List K] *)
Definition vertices := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) .
  Map.Sorted.keys g.

(* The edges as pairs, those from a smaller vertex first, and from one vertex in
 * the order of their ends.
 *)
(* Graph.Directed.edges *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> List (Product K K)] *)
Definition edges := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) .
  List.bind (vertices g)
    (fun (u : K) .
      List.map (Product.introduction u) (Menge.Sorted.convert.into.list (successors u g))).

Module count. (* Graph.Directed.count *)

(* The number of vertices, called the order of the graph in graph theory. *)
(* Graph.Directed.count.vertices *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> Nat0.Fast] *)
Definition vertices := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) .
  Map.Sorted.size g.

(* The number of edges, called the size of the graph in graph theory. *)
(* Graph.Directed.count.edges *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> Nat0.Fast] *)
Definition edges := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) .
  List.length (Graph.Directed.edges g).

End count. (* Graph.Directed.count *)

Module convert. (* Graph.Directed.convert *)

Module from. (* Graph.Directed.convert.from *)

(* The edges of [l] inserted from the left, with their ends as vertices. *)
(* Graph.Directed.convert.from.list *)
(* [forall {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop},
 *   Ordered compare lt -> List (Product K K) -> Directed compare]
 *)
Definition list
  := fun {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop}
      {C : Ordered compare lt} (l : List (Product K K)) .
  List.fold.left
    (fun (g : Directed compare) (p : Product K K) .
      insert.edge (Product.first p) (Product.second p) g)
    (empty compare) l.

End from. (* Graph.Directed.convert.from *)

End convert. (* Graph.Directed.convert *)

(* The vertices of [g] that [s] does not hold, counted. *)
(* Graph.Directed.unvisited *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> Menge.Sorted compare -> Nat0]
 *)
Local Definition unvisited := fun {K : Type} {compare : K -> K -> Comparison}
                                (g : Directed compare) (s : Menge.Sorted compare) .
  Nat0.Fast.convert.into.nat0
    (List.count (fun (v : K) . Bool.negate (Menge.Sorted.test.member v s)) (vertices g)).

(* What every step of the search lowers. *)
(* Graph.Directed.measure *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> Product (List K) (Menge.Sorted compare) -> Nat0]
 *)
Local Definition measure := fun {K : Type} {compare : K -> K -> Comparison}
                              (g : Directed compare)
                              (p : Product (List K) (Menge.Sorted compare)) .
  (Nat0.increment (Nat0.increment (Nat0.Fast.convert.into.nat0 (count.edges g)))
    * unvisited g (Product.second p)
  + Nat0.Fast.convert.into.nat0 (List.length (Product.first p)))%n0.

Module measure. (* Graph.Directed.measure *)

(* Graph.Directed.measure.skipping *)
Local Lemma skipping
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (x : K)
      (rest : List K) (s : Menge.Sorted compare),
      Induced (<)%n0 (measure g) (Product.introduction rest s)
        (Product.introduction (List.Cons x rest) s).
Proof.
  intros K compare g x rest s.
  lemma less
    : (measure &g (Product.introduction &rest &s)
      < measure &g (Product.introduction (List.Cons &x &rest) &s))%n0.
  {
    simpl measure, Product.first, Product.second in |- *.
    let proof one
      : List.length (List.Cons &x &rest) = Nat0.Fast.increment (List.length &rest)
      := Identity.reflexivity _.
    leibniz &one, (Nat0.Fast.conversion.incrementation (List.length &rest)) in |- *.
    ipso (Nat0.addition.order.strict.monotonicity _ _ _ (Nat0.incrementation.order.extensivity _)).
  }
  ipso (Induced.introduction &less).
Qed.

(* Visiting [x] counts one vertex fewer when it is one, and its successors,
 * fewer than the edges and two, weigh less than a vertex; when it is none it
 * has no successors.
 *)
(* Graph.Directed.measure.visiting *)
Local Lemma visiting
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (x : K) (rest : List K)
      (s : Menge.Sorted compare),
      Menge.Sorted.test.member x s = false ->
      Induced (<)%n0 (measure g)
        (Product.introduction
          (List.concat (Menge.Sorted.convert.into.list (successors x g)) rest)
          (Menge.Sorted.insert x s))
        (Product.introduction (List.Cons x rest) s).
Proof.
  intros K compare lt C g x rest s e.
  lemma increasing
    : forall (m : Nat0) (n : Nat0), (m < n)%n0 -> (Nat0.increment m < Nat0.increment n)%n0.
  {
    intros m n h.
    leibniz (Nat0.incrementation.specification &m), (Nat0.incrementation.specification &n) in |- *.
    ipso (Nat0.addition.order.strict.monotonicity _ _ _ &h).
  }
  lemma weakly
    : forall (m : Nat0) (n : Nat0), (m <= n)%n0 -> (Nat0.increment m <= Nat0.increment n)%n0.
  {
    intros m n h.
    leibniz (Nat0.incrementation.specification &m), (Nat0.incrementation.specification &n) in |- *.
    ipso (Nat0.addition.order.monotonicity _ _ _ &h).
  }
  lemma strict
    : forall (W : Nat0) (U : Nat0) (U' : Nat0) (S : Nat0) (R : Nat0),
        (U' < U)%n0 -> (S < W)%n0 -> (W * U' + (S + R) < W * U + Nat0.increment R)%n0.
  {
    intros W U U' S R less small.
    let proof a : (&R + &S < &R + &W)%n0 := Nat0.addition.order.strict.monotonicity &R &S &W &small.
    leibniz (Nat0.addition.commutativity &R &S), (Nat0.addition.commutativity &R &W) in &a.
    let proof b
      : (&W * &U' + (&S + &R) < &W * &U' + (&W + &R))%n0
      := Nat0.addition.order.strict.monotonicity (&W * &U')%n0 _ _ &a.
    lemma c : (&W * &U' + (&W + &R) = &W * (&U' + (Nat0.Positive Nat.One)) + &R)%n0.
    {
      leibniz
        (Nat0.multiplication.left.distributivity.over.addition &W &U' (Nat0.Positive Nat.One)%n0),
        (Nat0.multiplication.right.identity &W)
        in |- *.
      leibniz (Nat0.addition.associativity (&W * &U')%n0 &W &R) in |- *.
      quod idem est.
    }
    leibniz &c in &b.
    let proof d := Nat0.order.succession &U' &U &less.
    let proof f
      : (&W * (&U' + (Nat0.Positive Nat.One)) <= &W * &U)%n0
      := Nat0.multiplication.left.order.monotonicity &W _ _ &d.
    let proof h
      : (&W * (&U' + (Nat0.Positive Nat.One)) + &R <= &W * &U + &R)%n0
      := Nat0.addition.order.accumulation _ _ _ _ &f (Closure.Reflexive.reflexivity &R).
    let proof i
      : (&W * &U + &R < &W * &U + Nat0.increment &R)%n0
      := Nat0.addition.order.strict.monotonicity _ _ _ (Nat0.incrementation.order.extensivity &R).
    ipso (Nat0.order.strict.transitivity (Closure.Reflexive.right.absorption &b &h) &i).
  }
  lemma weak
    : forall (W : Nat0) (U : Nat0) (U' : Nat0) (R : Nat0),
        (U' <= U)%n0 -> (W * U' + (0 + R) < W * U + Nat0.increment R)%n0.
  {
    intros W U U' R le.
    match (Nat0.addition.identity &R) with | z _ end.
    leibniz &z in |- *.
    let proof f := Nat0.multiplication.left.order.monotonicity &W _ _ &le.
    let proof h
      : (&W * &U' + &R <= &W * &U + &R)%n0
      := Nat0.addition.order.accumulation _ _ _ _ &f (Closure.Reflexive.reflexivity &R).
    let proof i
      : (&W * &U + &R < &W * &U + Nat0.increment &R)%n0
      := Nat0.addition.order.strict.monotonicity _ _ _ (Nat0.incrementation.order.extensivity &R).
    ipso (Closure.Reflexive.left.absorption &h &i).
  }
  lemma monotone
    : forall (p : &K -> Bool) (p' : &K -> Bool) (l : List &K),
        (forall (v : &K), p' v = true -> p v = true) ->
        (Nat0.Fast.convert.into.nat0 (List.count p' l)
        <= Nat0.Fast.convert.into.nat0 (List.count p l))%n0.
  {
    intros p p' l imp.
    match &l with | | a l' by IH end per List.induction.
    - ipso (Closure.Reflexive.reflexivity _).
    - let proof cp
        : List.count &p (List.Cons &a &l')
          = match &p &a with
            | true  => Nat0.Fast.increment (List.count &p &l')
            | false => List.count &p &l'
            end
        := Identity.reflexivity _.
      let proof cq
        : List.count &p' (List.Cons &a &l')
          = match &p' &a with
            | true  => Nat0.Fast.increment (List.count &p' &l')
            | false => List.count &p' &l'
            end
        := Identity.reflexivity _.
      leibniz &cp, &cq in |- *.
      let proof up := Nat0.incrementation.order.extensivity
        (Nat0.Fast.convert.into.nat0 (List.count &p &l')).
      leibniz <- (Nat0.Fast.conversion.incrementation (List.count &p &l')) in &up.
      match (Bool.dichotomy (&p' &a)) with | t' | f' end.
      + let proof t := &imp &a &t'.
        leibniz &t', &t in |- *.
        let proof q := &weakly _ _ &IH.
        leibniz
          <- (Nat0.Fast.conversion.incrementation (List.count &p' &l')),
          <- (Nat0.Fast.conversion.incrementation (List.count &p &l'))
          in &q.
        ipso &q.
      + match (Bool.dichotomy (&p &a)) with | t | f end.
        * leibniz &f', &t in |- *.
          ipso (Closure.Reflexive.inclusion _ _ (Closure.Reflexive.left.absorption &IH &up)).
        * leibniz &f', &f in |- *.
          ipso &IH.
  }
  lemma strictly
    : forall (p : &K -> Bool) (p' : &K -> Bool) (l : List &K) (w : &K),
        (forall (v : &K), p' v = true -> p v = true) ->
        l contains_member w -> p w = true -> p' w = false ->
        (Nat0.Fast.convert.into.nat0 (List.count p' l)
        < Nat0.Fast.convert.into.nat0 (List.count p l))%n0.
  {
    intros p p' l w imp.
    match &l with | | a l' by IH end per List.induction.
    - intros c pw pw'.
      simpl Container.Contains, List.List_container, List.Contains in &c.
      ex &c quodlibet.
    - intros c pw pw'.
      let proof cp
        : List.count &p (List.Cons &a &l')
          = match &p &a with
            | true  => Nat0.Fast.increment (List.count &p &l')
            | false => List.count &p &l'
            end
        := Identity.reflexivity _.
      let proof cq
        : List.count &p' (List.Cons &a &l')
          = match &p' &a with
            | true  => Nat0.Fast.increment (List.count &p' &l')
            | false => List.count &p' &l'
            end
        := Identity.reflexivity _.
      leibniz &cp, &cq in |- *.
      let proof up := Nat0.incrementation.order.extensivity
        (Nat0.Fast.convert.into.nat0 (List.count &p &l')).
      leibniz <- (Nat0.Fast.conversion.incrementation (List.count &p &l')) in &up.
      simpl Container.Contains, List.List_container, List.Contains in &c.
      match &c with | same | c' end.
      + leibniz <- &same in |- *.
        leibniz &pw, &pw' in |- *.
        let proof m := &monotone &p &p' &l' &imp.
        ipso (Closure.Reflexive.left.absorption &m &up).
      + let proof less := &IH &c' &pw &pw'.
        match (Bool.dichotomy (&p' &a)) with | t' | f' end.
        * let proof t := &imp &a &t'.
          leibniz &t', &t in |- *.
          let proof q := &increasing _ _ &less.
          leibniz
            <- (Nat0.Fast.conversion.incrementation (List.count &p' &l')),
            <- (Nat0.Fast.conversion.incrementation (List.count &p &l'))
            in &q.
          ipso &q.
        * match (Bool.dichotomy (&p &a)) with | t | f end.
          -- leibniz &f', &t in |- *.
            ipso (Nat0.order.strict.transitivity &less &up).
          -- leibniz &f', &f in |- *.
            ipso &less.
  }
  lemma included
    : forall (l : List &K) (f : &K -> List (Product &K &K)) (y : &K),
        l contains_member y ->
        (Nat0.Fast.convert.into.nat0 (List.length (f y))
        <= Nat0.Fast.convert.into.nat0 (List.length (List.bind l f)))%n0.
  {
    intros l f y.
    match &l with | | a l' by IH end per List.induction.
    - intro c.
      simpl Container.Contains, List.List_container, List.Contains in &c.
      ex &c quodlibet.
    - intro c.
      let proof bd
        : List.bind (List.Cons &a &l') &f = List.concat (&f &a) (List.bind &l' &f)
        := Identity.reflexivity _.
      leibniz
        &bd,
        (List.length.additivity.over.concatenation (&f &a) (List.bind &l' &f)),
        (Nat0.Fast.conversion.addition (List.length (&f &a)) (List.length (List.bind &l' &f)))
        in |- *.
      simpl Container.Contains, List.List_container, List.Contains in &c.
      match &c with | same | c' end.
      + leibniz &same in |- *.
        let proof z
          := Nat0.addition.right.order.extensivity
              (Nat0.Fast.convert.into.nat0 (List.length (List.bind &l' &f)))
              (Nat0.Fast.convert.into.nat0 (List.length (&f &a))).
        leibniz
          (Nat0.addition.commutativity
            (Nat0.Fast.convert.into.nat0 (List.length (List.bind &l' &f)))
            (Nat0.Fast.convert.into.nat0 (List.length (&f &a))))
          in &z.
        ipso &z.
      + let proof below := &IH &c'.
        let proof z
          := Nat0.addition.right.order.extensivity
              (Nat0.Fast.convert.into.nat0 (List.length (&f &a)))
              (Nat0.Fast.convert.into.nat0 (List.length (List.bind &l' &f))).
        ipso (Closure.Reflexive.transitivity _ _ _ &below &z).
  }
  lemma kept
    : forall (v : &K),
        Bool.negate (Menge.Sorted.test.member v (Menge.Sorted.insert &x &s)) = true ->
        Bool.negate (Menge.Sorted.test.member v &s) = true.
  {
    intros v h.
    match (Bool.dichotomy (Menge.Sorted.test.member &v &s)) with | t | f end.
    - let proof m := modus aequans (Menge.Sorted.insertion.membership &x &v &s), (disjoin _, &t).
      leibniz &m in &h.
      simpl Bool.negate in &h.
      ex &h quodlibet.
    - leibniz &f in |- *.
      ipso (Identity.reflexivity true).
  }
  lemma less
    : (measure &g
        (Product.introduction
          (List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest)
          (Menge.Sorted.insert &x &s))
      < measure &g (Product.introduction (List.Cons &x &rest) &s))%n0.
  {
    simpl measure, unvisited, Product.first, Product.second in |- *.
    let proof one
      : List.length (List.Cons &x &rest) = Nat0.Fast.increment (List.length &rest)
      := Identity.reflexivity _.
    leibniz
      &one,
      (Nat0.Fast.conversion.incrementation (List.length &rest)),
      (List.length.additivity.over.concatenation
        (Menge.Sorted.convert.into.list (successors &x &g)) &rest),
      (Nat0.Fast.conversion.addition
        (List.length (Menge.Sorted.convert.into.list (successors &x &g))) (List.length &rest))
      in |- *.
    match (Bool.dichotomy (Map.Sorted.test.member &x &g)) with | t | f end.
    - let proof inside : vertices &g contains_member &x
        := modus aequans (Map.Sorted.keys.membership &x &g), &t.
      lemma px : Bool.negate (Menge.Sorted.test.member &x &s) = true.
      {
        leibniz &e in |- *.
        ipso (Identity.reflexivity true).
      }
      lemma px' : Bool.negate (Menge.Sorted.test.member &x (Menge.Sorted.insert &x &s)) = false.
      {
        leibniz
          (modus aequans (Menge.Sorted.insertion.membership &x &x &s), (disjoin (refl &x), _))
          in |- *.
        ipso (Identity.reflexivity false).
      }
      let proof fewer
        := &strictly
            (fun (v : &K) . Bool.negate (Menge.Sorted.test.member v &s))
            (fun (v : &K) . Bool.negate (Menge.Sorted.test.member v (Menge.Sorted.insert &x &s)))
            (vertices &g) &x &kept &inside &px &px'.
      let proof within
        : (Nat0.Fast.convert.into.nat0
            (List.length
              (List.map (Product.introduction &x)
                (Menge.Sorted.convert.into.list (successors &x &g))))
          <= Nat0.Fast.convert.into.nat0 (count.edges &g))%n0
        := &included (vertices &g)
            (fun (w : &K) .
              List.map (Product.introduction w) (Menge.Sorted.convert.into.list (successors w &g)))
            &x &inside.
      leibniz
        (List.mapping.preservation.length (Product.introduction &x)
          (Menge.Sorted.convert.into.list (successors &x &g)))
        in &within.
      let proof small
        : (Nat0.Fast.convert.into.nat0
            (List.length (Menge.Sorted.convert.into.list (successors &x &g)))
          < Nat0.increment (Nat0.increment (Nat0.Fast.convert.into.nat0 (count.edges &g))))%n0
        := Closure.Reflexive.left.absorption &within
            (Nat0.order.strict.transitivity
              (Nat0.incrementation.order.extensivity _) (Nat0.incrementation.order.extensivity _)).
      ipso (&strict _ _ _ _ _ &fewer &small).
    - lemma none : successors &x &g = Menge.Sorted.empty &compare.
      {
        simpl Map.Sorted.test.member in &f.
        simpl successors in |- *.
        match (Map.Sorted.find &x &g) with | | z end.
        - simpl Option.unwrap.or in |- *.
          quod idem est.
        - ex &f quodlibet.
      }
      leibniz &none in |- *.
      let proof fewer
        := &monotone
            (fun (v : &K) . Bool.negate (Menge.Sorted.test.member v &s))
            (fun (v : &K) . Bool.negate (Menge.Sorted.test.member v (Menge.Sorted.insert &x &s)))
            (vertices &g) &kept.
      ipso (&weak _ _ _ _ &fewer).
  }
  ipso (Induced.introduction &less).
Qed.

End measure. (* Graph.Directed.measure *)

(* One step of the depth-first search. *)
(* Graph.Directed.explore *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> forall (g : Directed compare),
 *   Induction.Step (Induced (<)%n0 (measure g))
 *     (fun (_ : Product (List K) (Menge.Sorted compare)) . Menge.Sorted compare)]
 *)
Local Definition explore
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (g : Directed compare) (p : Product (List K) (Menge.Sorted compare))
      (recurse
        : forall (q : Product (List K) (Menge.Sorted compare)),
            Induced (<)%n0 (measure g) q p -> Menge.Sorted compare) .
  match p as p0
    return
      (forall (q : Product (List K) (Menge.Sorted compare)),
        Induced (<)%n0 (measure g) q p0 -> Menge.Sorted compare)
      -> Menge.Sorted compare
  with
  | Product.introduction todo s =>
      match todo as t0
        return
          (forall (q : Product (List K) (Menge.Sorted compare)),
            Induced (<)%n0 (measure g) q (Product.introduction t0 s) -> Menge.Sorted compare)
          -> Menge.Sorted compare
      with
      | List.Nil =>
          fun (_
            : forall (q : Product (List K) (Menge.Sorted compare)),
                Induced (<)%n0 (measure g) q (Product.introduction List.Nil s)
                -> Menge.Sorted compare) .
            s
      | List.Cons x rest =>
          fun (recurse'
            : forall (q : Product (List K) (Menge.Sorted compare)),
                Induced (<)%n0 (measure g) q (Product.introduction (List.Cons x rest) s)
                -> Menge.Sorted compare) .
            match Menge.Sorted.test.member x s as b
              return Menge.Sorted.test.member x s = b -> Menge.Sorted compare
            with
            | true  =>
                fun (_ : Menge.Sorted.test.member x s = true) .
                  recurse' (Product.introduction rest s) (measure.skipping g x rest s)
            | false =>
                fun (e : Menge.Sorted.test.member x s = false) .
                  recurse'
                    (Product.introduction
                      (List.concat (Menge.Sorted.convert.into.list (successors x g)) rest)
                      (Menge.Sorted.insert x s))
                    (measure.visiting g x rest s e)
            end (Identity.reflexivity (Menge.Sorted.test.member x s))
      end
  end recurse.

(* The search from a state to its end: the visited vertices then. *)
(* Graph.Directed.search *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> Directed compare ->
 *   Product (List K) (Menge.Sorted compare) -> Menge.Sorted compare]
 *)
Local Definition search
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (g : Directed compare) (p : Product (List K) (Menge.Sorted compare)) .
  @WF.recursion (Product (List K) (Menge.Sorted compare)) (Induced (<)%n0 (measure g))
    (fun (_ : Product (List K) (Menge.Sorted compare)) . Menge.Sorted compare)
    (WF.induced.preservation (<)%n0 (measure g) Nat0_less_than_well_founded)
    (explore g) p.

(* The vertices reached from [u], [u] itself included, found by a depth-first
 * search.
 *)
(* Graph.Directed.reachable *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> Directed compare -> Menge.Sorted compare]
 *)
Definition reachable
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (u : K) (g : Directed compare) .
  search g (Product.introduction (List.Cons u List.Nil) (Menge.Sorted.empty compare)).

Module test. (* Graph.Directed.test *)

(* Whether [v] is a vertex of [g]. *)
(* Graph.Directed.test.member *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, K -> Directed compare -> Bool] *)
Definition member := fun {K : Type} {compare : K -> K -> Comparison} (v : K)
                      (g : Directed compare) .
  Map.Sorted.test.member v g.

(* Whether [g] has the edge from [u] to [v]. *)
(* Graph.Directed.test.edge *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, K -> K -> Directed compare -> Bool] *)
Definition edge := fun {K : Type} {compare : K -> K -> Comparison} (u : K) (v : K)
                    (g : Directed compare) .
  Menge.Sorted.test.member v (successors u g).

(* Whether two graphs have the same vertices and the same edges. *)
(* Graph.Directed.test.equivalent *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> Directed compare -> Bool]
 *)
Definition equivalent := fun {K : Type} {compare : K -> K -> Comparison} (g1 : Directed compare)
                          (g2 : Directed compare) .
  (List.equal_to (Ordered.equal_to compare) (vertices g1) (vertices g2)
  && List.fold.left
      (fun (b : Bool) (u : K) .
        b && Menge.Sorted.test.equivalent (successors u g1) (successors u g2))
      true (vertices g1))%bool.

(* Whether [v] is reached from [u], found by a depth-first search. *)
(* Graph.Directed.test.reachable *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> K -> Directed compare -> Bool]
 *)
Definition reachable
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (u : K) (v : K) (g : Directed compare) .
  Menge.Sorted.test.member v (Graph.Directed.reachable u g).

End test. (* Graph.Directed.test *)

(* [v] is a vertex of [g]. *)
(* Graph.Directed.Contains *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, K -> Directed compare -> Prop] *)
Definition Contains := fun {K : Type} {compare : K -> K -> Comparison} (v : K)
                        (g : Directed compare) .
  test.member v g = true.

(* [g] has the edge from [u] to [v]. *)
(* Graph.Directed.Edge *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, K -> K -> Directed compare -> Prop] *)
Definition Edge := fun {K : Type} {compare : K -> K -> Comparison} (u : K) (v : K)
                    (g : Directed compare) .
  test.edge u v g = true.

(* [v] is reached from [u] by zero or more edges. *)
(* Graph.Directed.Reachable *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, K -> K -> Directed compare -> Prop] *)
Definition Reachable := fun {K : Type} {compare : K -> K -> Comparison} (u : K) (v : K)
                          (g : Directed compare) .
  Closure.Reflexive (Closure.Transitive (fun (x : K) (y : K) . Edge x y g)) u v.

(* Every successor is a vertex: the operations keep it, but a map written by
 * hand need not have it.
 *)
(* Graph.Directed.Valid *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> Prop] *)
Definition Valid := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) .
  forall (u : K) (v : K), Edge u v g -> Contains v g.

(* The same vertices and the same edges, whatever the shapes of the trees. *)
(* Graph.Directed.Equivalent *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> Directed compare -> Prop]
 *)
Definition Equivalent := fun {K : Type} {compare : K -> K -> Comparison} (g1 : Directed compare)
                          (g2 : Directed compare) .
  (forall (v : K), test.member v g1 = test.member v g2)
  /\ (forall (u : K) (v : K), test.edge u v g1 = test.edge u v g2).

Module membership. (* Graph.Directed.membership *)

(* Graph.Directed.membership.reflection *)
Theorem reflection
  : forall {K : Type} {compare : K -> K -> Comparison} (v : K) (g : Directed compare),
      Assert (test.member v g) <-> Contains v g.
Proof.
  intros K compare v g.
  simpl Contains in |- *.
  ipso (Assert.specification (test.member &v &g)).
Qed.

End membership. (* Graph.Directed.membership *)

Module adjacency. (* Graph.Directed.adjacency *)

(* Graph.Directed.adjacency.reflection *)
Theorem reflection
  : forall {K : Type} {compare : K -> K -> Comparison} (u : K) (v : K) (g : Directed compare),
      Assert (test.edge u v g) <-> Edge u v g.
Proof.
  intros K compare u v g.
  simpl Edge in |- *.
  ipso (Assert.specification (test.edge &u &v &g)).
Qed.

End adjacency. (* Graph.Directed.adjacency *)

Module emptiness. (* Graph.Directed.emptiness *)

(* Graph.Directed.emptiness.membership *)
Theorem membership
  : forall {K : Type} (compare : K -> K -> Comparison) (v : K),
      test.member v (empty compare) = false.
Proof.
  intros K compare v.
  simpl test.member, Map.Sorted.test.member, empty in |- *.
  leibniz (Map.Sorted.emptiness &compare (Menge.Sorted &compare) &v) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* Graph.Directed.emptiness.adjacency *)
Theorem adjacency
  : forall {K : Type} (compare : K -> K -> Comparison) (u : K) (v : K),
      test.edge u v (empty compare) = false.
Proof.
  intros K compare u v.
  simpl test.edge, successors, empty in |- *.
  leibniz (Map.Sorted.emptiness &compare (Menge.Sorted &compare) &u) in |- *.
  simpl Option.unwrap.or in |- *.
  ipso (Menge.Sorted.emptiness &compare &v).
Qed.

(* Graph.Directed.emptiness.validity *)
Theorem validity : forall {K : Type} (compare : K -> K -> Comparison), Valid (empty compare).
Proof.
  intros K compare u v h.
  simpl Edge in &h.
  leibniz (emptiness.adjacency &compare &u &v) in &h.
  ex &h quodlibet.
Qed.

End emptiness. (* Graph.Directed.emptiness *)

Module insertion. (* Graph.Directed.insertion *)

Module vertex. (* Graph.Directed.insertion.vertex *)

(* Graph.Directed.insertion.vertex.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (x : K) (g : Directed compare),
      test.member x (insert.vertex v g) = true <-> x = v \/ test.member x g = true.
Proof.
  intros K compare lt C v x g.
  simpl test.member, insert.vertex in |- *.
  ipso (Map.Sorted.insertion.membership &x &v (successors &v &g) &g).
Qed.

(* The successors of every vertex stay as they are. *)
(* Graph.Directed.insertion.vertex.adjacency *)
Theorem adjacency
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (x : K) (y : K) (g : Directed compare),
      test.edge x y (insert.vertex v g) = test.edge x y g.
Proof.
  intros K compare lt C v x y g.
  simpl test.edge, insert.vertex in |- *.
  match (Bool.dichotomy (Ordered.equal_to &compare &x &v)) with | e | n end.
  - let proof same := modus aequans (Ordered.comparison.equality.reflection &x &v), &e.
    leibniz &same in |- *.
    simpl successors in |- *.
    leibniz
      (Map.Sorted.insertion.retrieval &v
        (Option.unwrap.or (Menge.Sorted.empty &compare) (Map.Sorted.find &v &g)) &g)
      in |- *.
    simpl Option.unwrap.or in |- *.
    quod idem est.
  - let proof different := modus aequans (Ordered.comparison.equality.refutation &x &v), &n.
    simpl successors in |- *.
    leibniz
      (Map.Sorted.insertion.independence &x &v
        (Option.unwrap.or (Menge.Sorted.empty &compare) (Map.Sorted.find &v &g)) &g &different)
      in |- *.
    quod idem est.
Qed.

(* Graph.Directed.insertion.vertex.validity *)
Theorem validity
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (g : Directed compare),
      Valid g -> Valid (insert.vertex v g).
Proof.
  intros K compare lt C v g valid x y h.
  simpl Edge in &h.
  leibniz (insertion.vertex.adjacency &v &x &y &g) in &h.
  let proof inside : Contains &y &g := &valid &x &y &h.
  simpl Contains in |- *.
  ipso (modus aequans (insertion.vertex.membership &v &y &g), (disjoin _, &inside)).
Qed.

End vertex. (* Graph.Directed.insertion.vertex *)

Module edge. (* Graph.Directed.insertion.edge *)

(* Graph.Directed.insertion.edge.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (x : K) (g : Directed compare),
      test.member x (insert.edge u v g) = true <-> x = u \/ x = v \/ test.member x g = true.
Proof.
  intros K compare lt C u v x g.
  simpl test.member, insert.edge in |- *.
  ipso
    (Biconditional.transitivity
      (Map.Sorted.insertion.membership &x &u
        (Menge.Sorted.insert &v (successors &u (insert.vertex &v &g))) (insert.vertex &v &g))
      (Disjunction.congruence (Biconditional.reflexivity (&x = &u))
        (insertion.vertex.membership &v &x &g))).
Qed.

(* Graph.Directed.insertion.edge.adjacency *)
Theorem adjacency
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (x : K) (y : K) (g : Directed compare),
      test.edge x y (insert.edge u v g) = true <-> (x = u /\ y = v) \/ test.edge x y g = true.
Proof.
  intros K compare lt C u v x y g.
  lemma here
    : forall (w : &K) (s : Menge.Sorted &compare) (m : Directed &compare),
        successors w (Map.Sorted.insert w s m) = s.
  {
    intros w s m.
    simpl successors in |- *.
    leibniz (Map.Sorted.insertion.retrieval &w &s &m) in |- *.
    simpl Option.unwrap.or in |- *.
    quod idem est.
  }
  lemma there
    : forall (w : &K) (z : &K) (s : Menge.Sorted &compare) (m : Directed &compare),
        ~ (w = z) -> successors w (Map.Sorted.insert z s m) = successors w m.
  {
    intros w z s m d.
    simpl successors in |- *.
    leibniz (Map.Sorted.insertion.independence &w &z &s &m &d) in |- *.
    quod idem est.
  }
  let proof kept := insertion.vertex.adjacency &v &x &y &g.
  simpl test.edge in &kept.
  simpl test.edge, insert.edge in |- *.
  match (Bool.dichotomy (Ordered.equal_to &compare &x &u)) with | e | n end.
  - let proof same := modus aequans (Ordered.comparison.equality.reflection &x &u), &e.
    leibniz &same in |- *.
    leibniz &same in &kept.
    leibniz
      (&here &u (Menge.Sorted.insert &v (successors &u (insert.vertex &v &g)))
        (insert.vertex &v &g))
      in |- *.
    let proof m := Menge.Sorted.insertion.membership &v &y (successors &u (insert.vertex &v &g)).
    leibniz &kept in &m.
    divide et impera.
    + intro h.
      modus aequans &m, &h |- d.
      match &d with | ye | found end.
      * ipso (disjoin (conjoin (refl &u), &ye), _).
      * ipso (disjoin _, &found).
    + intro h.
      match &h with | both | found end.
      * match &both with | _ ye end.
        ipso (modus aequans &m, (disjoin &ye, _)).
      * ipso (modus aequans &m, (disjoin _, &found)).
  - let proof different := modus aequans (Ordered.comparison.equality.refutation &x &u), &n.
    leibniz
      (&there &x &u (Menge.Sorted.insert &v (successors &u (insert.vertex &v &g)))
        (insert.vertex &v &g) &different)
      in |- *.
    leibniz &kept in |- *.
    divide et impera.
    + intro h.
      ipso (disjoin _, &h).
    + intro h.
      match &h with | both | found end.
      * match &both with | xu _ end.
        ex (&different &xu) quodlibet.
      * ipso &found.
Qed.

(* Graph.Directed.insertion.edge.validity *)
Theorem validity
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare),
      Valid g -> Valid (insert.edge u v g).
Proof.
  intros K compare lt C u v g valid x y h.
  simpl Edge in &h.
  modus aequans (insertion.edge.adjacency &u &v &x &y &g), &h |- d.
  simpl Contains in |- *.
  match &d with | both | found end.
  - match &both with | _ ye end.
    ipso (modus aequans (insertion.edge.membership &u &v &y &g), (disjoin _, (disjoin &ye, _))).
  - let proof inside : Contains &y &g := &valid &x &y &found.
    ipso (modus aequans (insertion.edge.membership &u &v &y &g), (disjoin _, (disjoin _, &inside))).
Qed.

End edge. (* Graph.Directed.insertion.edge *)

End insertion. (* Graph.Directed.insertion *)

Module removal. (* Graph.Directed.removal *)

Module vertex. (* Graph.Directed.removal.vertex *)

(* Graph.Directed.removal.vertex.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (x : K) (g : Directed compare),
      test.member x (remove.vertex v g) = true <-> test.member x g = true /\ ~ (x = v).
Proof.
  intros K compare lt C v x g.
  simpl test.member, remove.vertex in |- *.
  leibniz (Map.Sorted.mapping.membership (Menge.Sorted.remove &v) &x (Map.Sorted.remove &v &g))
    in |- *.
  ipso (Map.Sorted.removal.membership &x &v &g).
Qed.

(* Graph.Directed.removal.vertex.adjacency *)
Theorem adjacency
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (x : K) (y : K) (g : Directed compare),
      test.edge x y (remove.vertex v g) = true
      <-> test.edge x y g = true /\ ~ (x = v) /\ ~ (y = v).
Proof.
  intros K compare lt C v x y g.
  simpl test.edge, remove.vertex, successors in |- *.
  leibniz (Map.Sorted.mapping.search (Menge.Sorted.remove &v) &x (Map.Sorted.remove &v &g)) in |- *.
  match (Bool.dichotomy (Ordered.equal_to &compare &x &v)) with | e | n end.
  - let proof same := modus aequans (Ordered.comparison.equality.reflection &x &v), &e.
    leibniz &same in |- *.
    leibniz (Map.Sorted.removal.absence &v &g) in |- *.
    simpl Option.map, Option.unwrap.or in |- *.
    leibniz (Menge.Sorted.emptiness &compare &y) in |- *.
    divide et impera.
    + intro h.
      ex &h quodlibet.
    + intro h.
      match &h with | _ rest end.
      match &rest with | xv _ end.
      ex (&xv (refl &v)) quodlibet.
  - let proof different := modus aequans (Ordered.comparison.equality.refutation &x &v), &n.
    leibniz (Map.Sorted.removal.independence &x &v &g &different) in |- *.
    match (Map.Sorted.find &x &g) with | | s end.
    + simpl Option.map, Option.unwrap.or in |- *.
      leibniz (Menge.Sorted.emptiness &compare &y) in |- *.
      divide et impera.
      * intro h.
        ex &h quodlibet.
      * intro h.
        match &h with | f _ end.
        ex &f quodlibet.
    + simpl Option.map, Option.unwrap.or in |- *.
      let proof r := Menge.Sorted.removal.membership &v &y &s.
      divide et impera.
      * intro h.
        modus aequans &r, &h |- p.
        match &p with | found yv end.
        ipso (conjoin &found, (conjoin &different, &yv)).
      * intro h.
        match &h with | found rest end.
        match &rest with | _ yv end.
        ipso (modus aequans &r, (conjoin &found, &yv)).
Qed.

(* Graph.Directed.removal.vertex.validity *)
Theorem validity
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (g : Directed compare),
      Valid g -> Valid (remove.vertex v g).
Proof.
  intros K compare lt C v g valid x y h.
  simpl Edge in &h.
  modus aequans (removal.vertex.adjacency &v &x &y &g), &h |- p.
  match &p with | found rest end.
  match &rest with | _ yv end.
  let proof inside : Contains &y &g := &valid &x &y &found.
  simpl Contains in |- *.
  ipso (modus aequans (removal.vertex.membership &v &y &g), (conjoin &inside, &yv)).
Qed.

End vertex. (* Graph.Directed.removal.vertex *)

Module edge. (* Graph.Directed.removal.edge *)

(* Graph.Directed.removal.edge.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (x : K) (g : Directed compare),
      test.member x (remove.edge u v g) = test.member x g.
Proof.
  intros K compare lt C u v x g.
  simpl test.member, remove.edge in |- *.
  match (Map.Sorted.find &u &g) with | | s end |- f.
  - quod idem est.
  - match (Bool.dichotomy (Ordered.equal_to &compare &x &u)) with | e | n end.
    + let proof same := modus aequans (Ordered.comparison.equality.reflection &x &u), &e.
      leibniz &same in |- *.
      simpl Map.Sorted.test.member in |- *.
      leibniz (Map.Sorted.insertion.retrieval &u (Menge.Sorted.remove &v &s) &g), &f in |- *.
      simpl in |- *.
      quod idem est.
    + let proof different := modus aequans (Ordered.comparison.equality.refutation &x &u), &n.
      simpl Map.Sorted.test.member in |- *.
      leibniz (Map.Sorted.insertion.independence &x &u (Menge.Sorted.remove &v &s) &g &different)
        in |- *.
      quod idem est.
Qed.

(* Graph.Directed.removal.edge.adjacency *)
Theorem adjacency
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (x : K) (y : K) (g : Directed compare),
      test.edge x y (remove.edge u v g) = true <-> test.edge x y g = true /\ ~ (x = u /\ y = v).
Proof.
  intros K compare lt C u v x y g.
  lemma here
    : forall (w : &K) (s : Menge.Sorted &compare) (m : Directed &compare),
        successors w (Map.Sorted.insert w s m) = s.
  {
    intros w s m.
    simpl successors in |- *.
    leibniz (Map.Sorted.insertion.retrieval &w &s &m) in |- *.
    simpl Option.unwrap.or in |- *.
    quod idem est.
  }
  lemma there
    : forall (w : &K) (z : &K) (s : Menge.Sorted &compare) (m : Directed &compare),
        ~ (w = z) -> successors w (Map.Sorted.insert z s m) = successors w m.
  {
    intros w z s m d.
    simpl successors in |- *.
    leibniz (Map.Sorted.insertion.independence &w &z &s &m &d) in |- *.
    quod idem est.
  }
  simpl test.edge, remove.edge in |- *.
  match (Map.Sorted.find &u &g) with | | s end |- f.
  - divide et impera.
    + intro h.
      divide et impera.
      * ipso &h.
      * simpl (~ _) in |- *.
        intro both.
        match &both with | xu _ end.
        leibniz &xu in &h.
        simpl successors in &h.
        leibniz &f in &h.
        simpl Option.unwrap.or in &h.
        leibniz (Menge.Sorted.emptiness &compare &y) in &h.
        ex &h quodlibet.
    + intro h.
      match &h with | found _ end.
      ipso &found.
  - match (Bool.dichotomy (Ordered.equal_to &compare &x &u)) with | e | n end.
    + let proof same := modus aequans (Ordered.comparison.equality.reflection &x &u), &e.
      leibniz &same in |- *.
      leibniz (&here &u (Menge.Sorted.remove &v &s) &g) in |- *.
      lemma at' : successors &u &g = &s.
      {
        simpl successors in |- *.
        leibniz &f in |- *.
        simpl Option.unwrap.or in |- *.
        quod idem est.
      }
      leibniz &at' in |- *.
      let proof r := Menge.Sorted.removal.membership &v &y &s.
      divide et impera.
      * intro h.
        modus aequans &r, &h |- p.
        match &p with | found yv end.
        divide et impera.
        -- ipso &found.
        -- simpl (~ _) in |- *.
          intro both.
          match &both with | _ ye end.
          ex (&yv &ye) quodlibet.
      * intro h.
        match &h with | found other end.
        lemma yv : ~ (&y = &v).
        {
          simpl (~ _) in |- *.
          intro ye.
          ex (&other (conjoin (refl &u), &ye)) quodlibet.
        }
        ipso (modus aequans &r, (conjoin &found, &yv)).
    + let proof different := modus aequans (Ordered.comparison.equality.refutation &x &u), &n.
      leibniz (&there &x &u (Menge.Sorted.remove &v &s) &g &different) in |- *.
      divide et impera.
      * intro h.
        divide et impera.
        -- ipso &h.
        -- simpl (~ _) in |- *.
          intro both.
          match &both with | xu _ end.
          ex (&different &xu) quodlibet.
      * intro h.
        match &h with | found _ end.
        ipso &found.
Qed.

(* Graph.Directed.removal.edge.validity *)
Theorem validity
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare),
      Valid g -> Valid (remove.edge u v g).
Proof.
  intros K compare lt C u v g valid x y h.
  simpl Edge in &h.
  modus aequans (removal.edge.adjacency &u &v &x &y &g), &h |- p.
  match &p with | found _ end.
  let proof inside : Contains &y &g := &valid &x &y &found.
  simpl Contains in |- *.
  leibniz (removal.edge.membership &u &v &y &g) in |- *.
  ipso &inside.
Qed.

End edge. (* Graph.Directed.removal.edge *)

End removal. (* Graph.Directed.removal *)

Module vertices. (* Graph.Directed.vertices *)

(* Graph.Directed.vertices.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (g : Directed compare),
      test.member v g = true <-> vertices g contains_member v.
Proof.
  intros K compare lt C v g.
  ipso (Map.Sorted.keys.membership &v &g).
Qed.

End vertices. (* Graph.Directed.vertices *)

Module edges. (* Graph.Directed.edges *)

(* Graph.Directed.edges.adjacency *)
Theorem adjacency
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare),
      test.edge u v g = true <-> edges g contains_member (Product.introduction u v).
Proof.
  intros K compare lt C u v g.
  simpl edges in |- *.
  let proof b
    := List.binding.membership (vertices &g)
        (fun (w : &K) .
          List.map (Product.introduction w) (Menge.Sorted.convert.into.list (successors w &g)))
        (Product.introduction &u &v).
  divide et impera.
  - intro h.
    lemma vertex : test.member &u &g = true.
    {
      simpl test.member, Map.Sorted.test.member in |- *.
      simpl test.edge, successors in &h.
      match (Map.Sorted.find &u &g) with | | s end.
      - simpl Option.unwrap.or in &h.
        leibniz (Menge.Sorted.emptiness &compare &v) in &h.
        ex &h quodlibet.
      - quod idem est.
    }
    let proof listed := modus aequans (vertices.membership &u &g), &vertex.
    let proof inside
      := modus aequans (Menge.Sorted.conversion.membership &v (successors &u &g)), &h.
    let proof mapped
      := List.mapping.preservation.membership (Product.introduction &u) &v
          (Menge.Sorted.convert.into.list (successors &u &g)) &inside.
    ipso (modus aequans &b, (Exists.introduction &u (conjoin &listed, &mapped))).
  - intro h.
    modus aequans &b, &h |- w.
    match &w with | w' c end.
    match &c with | _ m end.
    modus aequans
      (List.mapping.membership.specification (Product.introduction &w') (Product.introduction &u &v)
        (Menge.Sorted.convert.into.list (successors &w' &g))), &m |- z.
    match &z with | z' d end.
    match &d with | inside e end.
    match (Product.introduction.injectivity &e) with | uw vz end.
    leibniz &uw, &vz in |- *.
    ipso (modus aequans (Menge.Sorted.conversion.membership &z' (successors &w' &g)), &inside).
Qed.

End edges. (* Graph.Directed.edges *)

Module counting. (* Graph.Directed.counting *)

Module vertices. (* Graph.Directed.counting.vertices *)

(* Graph.Directed.counting.vertices.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare),
      count.vertices g = List.length (vertices g).
Proof.
  intros K compare g.
  simpl count.vertices, vertices in |- *.
  ipso (symm (Map.Sorted.keys.length &g)).
Qed.

(* Graph.Directed.counting.vertices.emptiness *)
Theorem emptiness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare),
      count.vertices g = Nat0.Fast.Zero <-> forall (v : K), test.member v g = false.
Proof.
  intros K compare lt C g.
  leibniz (counting.vertices.specification &g) in |- *.
  lemma listed : forall (v : &K), test.member v &g = true <-> vertices &g contains_member v.
  {
    intro v.
    ipso (vertices.membership &v &g).
  }
  match (vertices &g) with | | b l end.
  - divide et impera.
    + intros z v.
      match (Bool.dichotomy (test.member &v &g)) with | t | f end.
      * modus aequans (&listed &v), &t |- c.
        simpl Container.Contains, List.List_container, List.Contains in &c.
        ex &c quodlibet.
      * ipso &f.
    + intro h.
      simpl List.length in |- *.
      quod idem est.
  - divide et impera.
    + intro h.
      lemma positive : forall (n : Nat0.Fast), ~ (Nat0.Fast.increment n = Nat0.Fast.Zero).
      {
        intro n.
        simpl (~ _) in |- *.
        intro e.
        match &n with | | p end; simpl Nat0.Fast.increment in &e; ex &e quodlibet.
      }
      ex (&positive (List.length &l) &h) quodlibet.
    + intro h.
      lemma first : (&b :: &l)%list contains_member &b.
      {
        simpl Container.Contains, List.List_container, List.Contains in |- *.
        ipso (disjoin (refl &b), _).
      }
      modus aequans (&listed &b), &first |- m.
      leibniz (&h &b) in &m.
      ex &m quodlibet.
Qed.

End vertices. (* Graph.Directed.counting.vertices *)

End counting. (* Graph.Directed.counting *)

Module conversion. (* Graph.Directed.conversion *)

Module list. (* Graph.Directed.conversion.list *)

(* Graph.Directed.conversion.list.adjacency *)
Theorem adjacency
  : forall {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop}
      {C : Ordered compare lt} (l : List (Product K K)) (x : K) (y : K),
      test.edge x y (convert.from.list compare l) = true
      <-> l contains_member (Product.introduction x y).
Proof.
  intros K compare lt C l x y.
  lemma folded
    : forall (l' : List (Product &K &K)) (g0 : Directed &compare),
        test.edge &x &y
          (List.fold.left
            (fun (g : Directed &compare) (p : Product &K &K) .
              insert.edge (Product.first p) (Product.second p) g)
            g0 l')
        = true
        <-> l' contains_member (Product.introduction &x &y) \/ test.edge &x &y g0 = true.
  {
    intro l'.
    simpl Container.Contains, List.List_container in |- *.
    match &l' with | | p l'' by IH end per List.induction.
    - intro g0.
      simpl in |- *.
      divide et impera.
      + intro h.
        ipso (disjoin _, &h).
      + intro h.
        match &h with | z | h' end.
        * ex &z quodlibet.
        * ipso &h'.
    - intro g0.
      simpl List.fold.left, List.Contains in |- *.
      match &p with | a c end.
      let proof step := &IH (insert.edge &a &c &g0).
      let proof added := insertion.edge.adjacency &a &c &x &y &g0.
      simpl Product.first, Product.second in |- *.
      divide et impera.
      + intro h.
        modus aequans &step, &h |- d.
        match &d with | later | edge end.
        * ipso (disjoin (disjoin _, &later), _).
        * modus aequans &added, &edge |- d'.
          match &d' with | both | old end.
          -- match &both with | xa yc end.
            leibniz &xa, &yc in |- *.
            ipso (disjoin (disjoin (refl _), _), _).
          -- ipso (disjoin _, &old).
      + intro h.
        match &h with | front | old end.
        * match &front with | e | later end.
          -- match (Product.introduction.injectivity &e) with | xa yc end.
            ipso
              (modus aequans &step,
                (disjoin _, (modus aequans &added, (disjoin (conjoin &xa, &yc), _)))).
          -- ipso (modus aequans &step, (disjoin &later, _)).
        * ipso (modus aequans &step, (disjoin _, (modus aequans &added, (disjoin _, &old)))).
  }
  simpl convert.from.list in |- *.
  let proof f := &folded &l (empty &compare).
  leibniz (emptiness.adjacency &compare &x &y) in &f.
  divide et impera.
  - intro h.
    modus aequans &f, &h |- d.
    match &d with | inside | z end.
    + ipso &inside.
    + ex &z quodlibet.
  - intro h.
    ipso (modus aequans &f, (disjoin &h, _)).
Qed.

(* Graph.Directed.conversion.list.validity *)
Theorem validity
  : forall {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop}
      {C : Ordered compare lt} (l : List (Product K K)),
      Valid (convert.from.list compare l).
Proof.
  intros K compare lt C l.
  lemma folded
    : forall (l' : List (Product &K &K)) (g0 : Directed &compare),
        Valid g0
        -> Valid
            (List.fold.left
              (fun (g : Directed &compare) (p : Product &K &K) .
                insert.edge (Product.first p) (Product.second p) g)
              g0 l').
  {
    intro l'.
    match &l' with | | p l'' by IH end per List.induction.
    - intros g0 valid.
      simpl List.fold.left in |- *.
      ipso &valid.
    - intros g0 valid.
      simpl List.fold.left in |- *.
      ipso
        (&IH (insert.edge (Product.first &p) (Product.second &p) &g0)
          (insertion.edge.validity (Product.first &p) (Product.second &p) &g0 &valid)).
  }
  simpl convert.from.list in |- *.
  ipso (&folded &l (empty &compare) (emptiness.validity &compare)).
Qed.

End list. (* Graph.Directed.conversion.list *)

End conversion. (* Graph.Directed.conversion *)

Module equivalence. (* Graph.Directed.equivalence *)

(* Graph.Directed.equivalence.reflexivity *)
Theorem reflexivity
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare), Equivalent g g.
Proof.
  intros K compare g.
  simpl Equivalent in |- *.
  divide et impera.
  - intro v.
    quod idem est.
  - intros u v.
    quod idem est.
Qed.

(* Graph.Directed.equivalence.symmetry *)
Theorem symmetry
  : forall {K : Type} {compare : K -> K -> Comparison}
      (g1 : Directed compare) (g2 : Directed compare),
      Equivalent g1 g2 -> Equivalent g2 g1.
Proof.
  intros K compare g1 g2 h.
  simpl Equivalent in &h |- *.
  match &h with | m e end.
  divide et impera.
  - intro v.
    ipso (symm (&m &v)).
  - intros u v.
    ipso (symm (&e &u &v)).
Qed.

(* Graph.Directed.equivalence.transitivity *)
Theorem transitivity
  : forall {K : Type} {compare : K -> K -> Comparison}
      (g1 : Directed compare) (g2 : Directed compare) (g3 : Directed compare),
      Equivalent g1 g2 -> Equivalent g2 g3 -> Equivalent g1 g3.
Proof.
  intros K compare g1 g2 g3 h12 h23.
  simpl Equivalent in &h12, &h23 |- *.
  match &h12 with | m12 e12 end.
  match &h23 with | m23 e23 end.
  divide et impera.
  - intro v.
    ipso (trans (&m12 &v), (&m23 &v)).
  - intros u v.
    ipso (trans (&e12 &u &v), (&e23 &u &v)).
Qed.

(* Two graphs of the same vertices list them alike, the lists being sorted. *)
(* Graph.Directed.equivalence.reflection *)
Theorem reflection
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g1 : Directed compare) (g2 : Directed compare),
      test.equivalent g1 g2 = true <-> Equivalent g1 g2.
Proof.
  intros K compare lt C g1 g2.
  lemma folded
    : forall (p : &K -> Bool) (l : List &K) (a : Bool),
        List.fold.left (fun (b : Bool) (u : &K) . (b && p u)%bool) a l = true
        <-> a = true /\ (forall (u : &K), l contains_member u -> p u = true).
  {
    intros p l.
    match &l with | | w l' by IH end per List.induction.
    - intro a.
      simpl List.fold.left in |- *.
      divide et impera.
      + intro h.
        divide et impera.
        * ipso &h.
        * intros u c.
          simpl Container.Contains, List.List_container, List.Contains in &c.
          ex &c quodlibet.
      + intro h.
        match &h with | ha _ end.
        ipso &ha.
    - intro a.
      simpl List.fold.left in |- *.
      let proof step := &IH (&a && &p &w)%bool.
      let proof split := Bool.conjunction.truth.specification &a (&p &w).
      divide et impera.
      + intro h.
        modus aequans &step, &h |- d.
        match &d with | aw rest end.
        modus aequans &split, &aw |- e.
        match &e with | ha pw end.
        divide et impera.
        * ipso &ha.
        * intros u c.
          simpl Container.Contains, List.List_container, List.Contains in &c.
          match &c with | uw | c' end.
          -- leibniz &uw in |- *.
            ipso &pw.
          -- ipso (&rest &u &c').
      + intro h.
        match &h with | ha all end.
        lemma inw : (&w :: &l')%list contains_member &w.
        {
          simpl Container.Contains, List.List_container, List.Contains in |- *.
          ipso (disjoin (refl &w), _).
        }
        lemma rest : forall (u : &K), &l' contains_member u -> &p u = true.
        {
          intros u c.
          lemma inl : (&w :: &l')%list contains_member &u.
          {
            simpl Container.Contains, List.List_container, List.Contains in |- *.
            simpl Container.Contains, List.List_container in &c.
            ipso (disjoin _, &c).
          }
          ipso (&all &u &inl).
        }
        ipso
          (modus aequans &step,
            (conjoin (modus aequans &split, (conjoin &ha, (&all &w &inw))), &rest)).
  }
  lemma bools : forall (b1 : Bool) (b2 : Bool), (b1 = true <-> b2 = true) -> b1 = b2.
  {
    intros b1 b2 h.
    match &b1 with | | end; match &b2 with | | end.
    - quod idem est.
    - ex (modus aequans &h, (refl true)) quodlibet.
    - ex (modus aequans &h, (refl true)) quodlibet.
    - quod idem est.
  }
  simpl test.equivalent in |- *.
  let proof both
    := Bool.conjunction.truth.specification
        (List.equal_to (Ordered.equal_to &compare) (vertices &g1) (vertices &g2))
        (List.fold.left
          (fun (b : Bool) (u : &K) .
            (b && Menge.Sorted.test.equivalent (successors u &g1) (successors u &g2))%bool)
          true (vertices &g1)).
  let proof lists := List.equality.reflection (vertices &g1) (vertices &g2).
  let proof all
    := &folded (fun (u : &K) . Menge.Sorted.test.equivalent (successors u &g1) (successors u &g2))
        (vertices &g1) true.
  divide et impera.
  - intro h.
    modus aequans &both, &h |- parts.
    match &parts with | l12 f end.
    let proof same := modus aequans &lists, &l12.
    modus aequans &all, &f |- fparts.
    match &fparts with | _ each end.
    simpl Equivalent in |- *.
    divide et impera.
    + intro v.
      let proof m1 := vertices.membership &v &g1.
      let proof m2 := vertices.membership &v &g2.
      leibniz &same in &m1.
      ipso (&bools _ _ (Biconditional.transitivity &m1 (Biconditional.symmetry &m2))).
    + intros u v.
      match (Bool.dichotomy (test.member &u &g1)) with | t | n end.
      * let proof inside := modus aequans (vertices.membership &u &g1), &t.
        let proof eqv := &each &u &inside.
        let proof ms
          := modus aequans
              (Menge.Sorted.equivalence.reflection (successors &u &g1) (successors &u &g2)), &eqv.
        simpl test.edge in |- *.
        ipso (&ms &v).
      * lemma n2 : test.member &u &g2 = false.
        {
          let proof m1 := vertices.membership &u &g1.
          let proof m2 := vertices.membership &u &g2.
          leibniz &same in &m1.
          match (Bool.dichotomy (test.member &u &g2)) with | t2 | f2 end.
          - let proof c := modus aequans &m2, &t2.
            let proof back := modus aequans &m1, &c.
            leibniz &n in &back.
            ex &back quodlibet.
          - ipso &f2.
        }
        lemma none
          : forall (g : Directed &compare),
              test.member &u g = false -> successors &u g = Menge.Sorted.empty &compare.
        {
          intros g z.
          simpl test.member, Map.Sorted.test.member in &z.
          simpl successors in |- *.
          match (Map.Sorted.find &u &g) with | | s end.
          - simpl Option.unwrap.or in |- *.
            quod idem est.
          - ex &z quodlibet.
        }
        simpl test.edge in |- *.
        leibniz (&none &g1 &n), (&none &g2 &n2) in |- *.
        quod idem est.
  - intro h.
    simpl Equivalent in &h.
    match &h with | m e end.
    lemma listed : vertices &g1 = vertices &g2.
    {
      lemma irreflexive : forall (a : &K), Ordered.less_than &compare a a = false.
      {
        intro a.
        lemma le : Closure.Reflexive &lt &a &a.
        {
          simpl Closure.Reflexive in |- *.
          ipso (disjoin (Identity.reflexivity &a), _).
        }
        ipso (modus aequans (Ordered.order.strict.refutation &a &a), &le).
      }
      lemma transitive
        : forall (a : &K) (b : &K) (c : &K),
            Ordered.less_than &compare a b = true ->
            Ordered.less_than &compare b c = true ->
            Ordered.less_than &compare a c = true.
      {
        intros a b c ab bc.
        let proof ab' := modus aequans (Ordered.order.strict.reflection &a &b), &ab.
        let proof bc' := modus aequans (Ordered.order.strict.reflection &b &c), &bc.
        ipso
          (modus aequans (Ordered.order.strict.reflection &a &c),
            (Ordered.transitivity &a &b &c &ab' &bc')).
      }
      lemma members
        : forall (a : &K), vertices &g1 contains_member a <-> vertices &g2 contains_member a.
      {
        intro a.
        let proof m1 := vertices.membership &a &g1.
        let proof m2 := vertices.membership &a &g2.
        leibniz (&m &a) in &m1.
        ipso (Biconditional.transitivity (Biconditional.symmetry &m1) &m2).
      }
      ipso
        (List.sortedness.uniqueness (Ordered.less_than &compare) &irreflexive &transitive
          (vertices &g1) (vertices &g2) (Map.Sorted.keys.order &g1) (Map.Sorted.keys.order &g2)
          &members).
    }
    lemma each
      : forall (u : &K),
          vertices &g1 contains_member u
          -> Menge.Sorted.test.equivalent (successors u &g1) (successors u &g2) = true.
    {
      intros u c.
      ipso
        (modus aequans
          (Menge.Sorted.equivalence.reflection (successors &u &g1) (successors &u &g2)), (&e &u)).
    }
    ipso
      (modus aequans &both,
        (conjoin (modus aequans &lists, &listed),
          (modus aequans &all, (conjoin (refl true), &each)))).
Qed.

End equivalence. (* Graph.Directed.equivalence *)

Module searching. (* Graph.Directed.searching *)

(* Graph.Directed.searching.extensionality *)
Local Lemma extensionality
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare),
      Induction.Step.Extensional (explore g).
Proof.
  intros K compare lt C g p f1 f2 h.
  match &p with | introduction todo s end.
  match &todo with | | x rest end.
  - simpl explore in |- *.
    quod idem est.
  - simpl explore in |- *.
    lemma both
      : forall (b : Bool) (q : Menge.Sorted.test.member &x &s = b),
          match b as b' return Menge.Sorted.test.member &x &s = b' -> Menge.Sorted &compare with
          | true  =>
              fun (_ : Menge.Sorted.test.member &x &s = true) .
                &f1 (Product.introduction &rest &s) (measure.skipping &g &x &rest &s)
          | false =>
              fun (e : Menge.Sorted.test.member &x &s = false) .
                &f1
                  (Product.introduction
                    (List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest)
                    (Menge.Sorted.insert &x &s))
                  (measure.visiting &g &x &rest &s e)
          end q
          = match b as b' return Menge.Sorted.test.member &x &s = b' -> Menge.Sorted &compare with
            | true  =>
                fun (_ : Menge.Sorted.test.member &x &s = true) .
                  &f2 (Product.introduction &rest &s) (measure.skipping &g &x &rest &s)
            | false =>
                fun (e : Menge.Sorted.test.member &x &s = false) .
                  &f2
                    (Product.introduction
                      (List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest)
                      (Menge.Sorted.insert &x &s))
                    (measure.visiting &g &x &rest &s e)
            end q.
    {
      intros b q.
      match &b with | | end.
      - ipso (&h _ _).
      - ipso (&h _ _).
    }
    ipso (&both _ (Identity.reflexivity _)).
Qed.

(* Graph.Directed.searching.unfolding *)
Local Lemma unfolding
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (p : Product (List K) (Menge.Sorted compare)),
      search g p
      = explore g p
          (fun (q : Product (List K) (Menge.Sorted compare))
              (_ : Induced (<)%n0 (measure g) q p) .
            search g q).
Proof.
  intros K compare lt C g p.
  ipso
    (WF.recursion.unfolding
      (W := WF.induced.preservation (<)%n0 (measure &g) Nat0_less_than_well_founded)
      (searching.extensionality &g) &p).
Qed.

(* Graph.Directed.searching.ending *)
Local Lemma ending
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (s : Menge.Sorted compare),
      search g (Product.introduction List.Nil s) = s.
Proof.
  intros K compare lt C g s.
  leibniz (searching.unfolding &g (Product.introduction List.Nil &s)) in |- *.
  simpl explore in |- *.
  quod idem est.
Qed.

(* Graph.Directed.searching.skipping *)
Local Lemma skipping
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (x : K) (rest : List K)
      (s : Menge.Sorted compare),
      Menge.Sorted.test.member x s = true ->
      search g (Product.introduction (List.Cons x rest) s) = search g (Product.introduction rest s).
Proof.
  intros K compare lt C g x rest s t.
  leibniz (searching.unfolding &g (Product.introduction (List.Cons &x &rest) &s)) in |- *.
  simpl explore in |- *.
  lemma convoy
    : forall (b : Bool) (q : Menge.Sorted.test.member &x &s = b),
        b = true ->
        match b as b' return Menge.Sorted.test.member &x &s = b' -> Menge.Sorted &compare with
        | true  => fun (_ : Menge.Sorted.test.member &x &s = true) .
            search &g (Product.introduction &rest &s)
        | false => fun (_ : Menge.Sorted.test.member &x &s = false) .
            search &g
              (Product.introduction
                (List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest)
                (Menge.Sorted.insert &x &s))
        end q
        = search &g (Product.introduction &rest &s).
  {
    intros b q bt.
    match &b with | | end.
    - quod idem est.
    - ex &bt quodlibet.
  }
  ipso (&convoy _ (Identity.reflexivity _) &t).
Qed.

(* Graph.Directed.searching.visiting *)
Local Lemma visiting
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (x : K) (rest : List K)
      (s : Menge.Sorted compare),
      Menge.Sorted.test.member x s = false ->
      search g (Product.introduction (List.Cons x rest) s)
      = search g
          (Product.introduction
            (List.concat (Menge.Sorted.convert.into.list (successors x g)) rest)
            (Menge.Sorted.insert x s)).
Proof.
  intros K compare lt C g x rest s f.
  leibniz (searching.unfolding &g (Product.introduction (List.Cons &x &rest) &s)) in |- *.
  simpl explore in |- *.
  lemma convoy
    : forall (b : Bool) (q : Menge.Sorted.test.member &x &s = b),
        b = false ->
        match b as b' return Menge.Sorted.test.member &x &s = b' -> Menge.Sorted &compare with
        | true  => fun (_ : Menge.Sorted.test.member &x &s = true) .
            search &g (Product.introduction &rest &s)
        | false => fun (_ : Menge.Sorted.test.member &x &s = false) .
            search &g
              (Product.introduction
                (List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest)
                (Menge.Sorted.insert &x &s))
        end q
        = search &g
            (Product.introduction
              (List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest)
              (Menge.Sorted.insert &x &s)).
  {
    intros b q bf.
    match &b with | | end.
    - ex &bf quodlibet.
    - quod idem est.
  }
  ipso (&convoy _ (Identity.reflexivity _) &f).
Qed.

(* A vertex reached from a reached one by an edge is reached. *)
(* Graph.Directed.searching.extension *)
Local Lemma extension
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (u : K) (x : K)
      (w : K),
      Reachable u x g -> Edge x w g -> Reachable u w g.
Proof.
  intros K compare g u x w r e.
  simpl Reachable in &r |- *.
  match &r with | same | path end.
  - leibniz &same in |- *.
    ipso (disjoin _, (Closure.Transitive.step _ &x &w &e)).
  - ipso
      (disjoin _,
        (Closure.Transitive.transitivity &u &x &w &path (Closure.Transitive.step _ &x &w &e))).
Qed.

(* Everything the search visits is reached from [u], when what it starts
 * from is.
 *)
(* Graph.Directed.searching.soundness *)
Local Lemma soundness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (u : K)
      (p : Product (List K) (Menge.Sorted compare)),
      (forall (v : K), Menge.Sorted.test.member v (Product.second p) = true -> Reachable u v g) ->
      (forall (v : K), Product.first p contains_member v -> Reachable u v g) ->
      forall (v : K), Menge.Sorted.test.member v (search g p) = true -> Reachable u v g.
Proof.
  intros K compare lt C g u p.
  lemma step
    : forall (q : Product (List &K) (Menge.Sorted &compare)),
        (forall (q' : Product (List &K) (Menge.Sorted &compare)),
          Induced (<)%n0 (measure &g) q' q ->
          (forall (v : &K),
            Menge.Sorted.test.member v (Product.second q') = true -> Reachable &u v &g) ->
          (forall (v : &K), Product.first q' contains_member v -> Reachable &u v &g) ->
          forall (v : &K), Menge.Sorted.test.member v (search &g q') = true -> Reachable &u v &g) ->
        (forall (v : &K),
          Menge.Sorted.test.member v (Product.second q) = true -> Reachable &u v &g) ->
        (forall (v : &K), Product.first q contains_member v -> Reachable &u v &g) ->
        forall (v : &K), Menge.Sorted.test.member v (search &g q) = true -> Reachable &u v &g.
  {
    intros q IH visited listed v m.
    match &q with | introduction todo s end.
    match &todo with | | x rest end.
    - leibniz (searching.ending &g &s) in &m.
      ipso (&visited &v &m).
    - lemma later : forall (w : &K), &rest contains_member w -> Reachable &u w &g.
      {
        intros w c.
        ipso (&listed &w (disjoin _, &c)).
      }
      match (Bool.dichotomy (Menge.Sorted.test.member &x &s)) with | t | e end.
      + leibniz (searching.skipping &g &x &rest &s &t) in &m.
        ipso (&IH _ (measure.skipping &g &x &rest &s) &visited &later &v &m).
      + leibniz (searching.visiting &g &x &rest &s &e) in &m.
        lemma visited'
          : forall (w : &K),
              Menge.Sorted.test.member w (Menge.Sorted.insert &x &s) = true -> Reachable &u w &g.
        {
          intros w z.
          modus aequans (Menge.Sorted.insertion.membership &x &w &s), &z |- d.
          match &d with | same | old end.
          - leibniz &same in |- *.
            ipso (&listed &x (disjoin (refl &x), _)).
          - ipso (&visited &w &old).
        }
        lemma listed'
          : forall (w : &K),
              List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest
              contains_member w
              -> Reachable &u w &g.
        {
          intros w c.
          modus aequans
            (List.membership.distributivity.over.concatenation &w
              (Menge.Sorted.convert.into.list (successors &x &g)) &rest), &c |- d.
          match &d with | next | old end.
          - let proof edge : Edge &x &w &g
              := modus aequans
                  (Menge.Sorted.conversion.membership &w (successors &x &g)), &next.
            ipso (searching.extension &g &u &x &w (&listed &x (disjoin (refl &x), _)) &edge).
          - ipso (&later &w &old).
        }
        ipso (&IH _ (measure.visiting &g &x &rest &s &e) &visited' &listed' &v &m).
  }
  ipso
    (@WF.recursion (Product (List &K) (Menge.Sorted &compare)) (Induced (<)%n0 (measure &g))
      (fun (q : Product (List &K) (Menge.Sorted &compare)) .
        (forall (v : &K),
          Menge.Sorted.test.member v (Product.second q) = true -> Reachable &u v &g) ->
        (forall (v : &K), Product.first q contains_member v -> Reachable &u v &g) ->
        forall (v : &K), Menge.Sorted.test.member v (search &g q) = true -> Reachable &u v &g)
      (WF.induced.preservation (<)%n0 (measure &g) Nat0_less_than_well_founded)
      &step &p).
Qed.

(* The search keeps what it starts from and ends with a set closed under the
 * edges, when every visited vertex has its successors visited or still to
 * visit.
 *)
(* Graph.Directed.searching.completeness *)
Local Lemma completeness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare)
      (p : Product (List K) (Menge.Sorted compare)),
      (forall (w : K) (y : K),
        Menge.Sorted.test.member w (Product.second p) = true -> Edge w y g ->
        Menge.Sorted.test.member y (Product.second p) = true
        \/ Product.first p contains_member y) ->
      (forall (v : K),
        Menge.Sorted.test.member v (Product.second p) = true ->
        Menge.Sorted.test.member v (search g p) = true)
      /\ (forall (v : K),
            Product.first p contains_member v -> Menge.Sorted.test.member v (search g p) = true)
      /\ (forall (w : K) (y : K),
            Menge.Sorted.test.member w (search g p) = true -> Edge w y g ->
            Menge.Sorted.test.member y (search g p) = true).
Proof.
  intros K compare lt C g p.
  lemma step
    : forall (q : Product (List &K) (Menge.Sorted &compare)),
        (forall (q' : Product (List &K) (Menge.Sorted &compare)),
          Induced (<)%n0 (measure &g) q' q ->
          (forall (w : &K) (y : &K),
            Menge.Sorted.test.member w (Product.second q') = true -> Edge w y &g ->
            Menge.Sorted.test.member y (Product.second q') = true
            \/ Product.first q' contains_member y) ->
          (forall (v : &K),
            Menge.Sorted.test.member v (Product.second q') = true ->
            Menge.Sorted.test.member v (search &g q') = true)
          /\ (forall (v : &K),
                Product.first q' contains_member v
                -> Menge.Sorted.test.member v (search &g q') = true)
          /\ (forall (w : &K) (y : &K),
                Menge.Sorted.test.member w (search &g q') = true -> Edge w y &g ->
                Menge.Sorted.test.member y (search &g q') = true)) ->
        (forall (w : &K) (y : &K),
          Menge.Sorted.test.member w (Product.second q) = true -> Edge w y &g ->
          Menge.Sorted.test.member y (Product.second q) = true
          \/ Product.first q contains_member y) ->
        (forall (v : &K),
          Menge.Sorted.test.member v (Product.second q) = true ->
          Menge.Sorted.test.member v (search &g q) = true)
        /\ (forall (v : &K),
              Product.first q contains_member v
              -> Menge.Sorted.test.member v (search &g q) = true)
        /\ (forall (w : &K) (y : &K),
              Menge.Sorted.test.member w (search &g q) = true -> Edge w y &g ->
              Menge.Sorted.test.member y (search &g q) = true).
  {
    intros q IH closed.
    match &q with | introduction todo s end.
    simpl Product.first, Product.second in &closed |- *.
    match &todo with | | x rest end.
    - leibniz (searching.ending &g &s) in |- *.
      divide et impera.
      + intros v z.
        ipso &z.
      + divide et impera.
        * intros v c.
          simpl Container.Contains, List.List_container, List.Contains in &c.
          ex &c quodlibet.
        * intros w y z e.
          let proof d := &closed &w &y &z &e.
          match &d with | inside | c end.
          -- ipso &inside.
          -- simpl Container.Contains, List.List_container, List.Contains in &c.
            ex &c quodlibet.
    - match (Bool.dichotomy (Menge.Sorted.test.member &x &s)) with | e | n end.
      + leibniz (searching.skipping &g &x &rest &s &e) in |- *.
        lemma closed'
          : forall (w : &K) (y : &K),
              Menge.Sorted.test.member w &s = true -> Edge w y &g ->
              Menge.Sorted.test.member y &s = true \/ &rest contains_member y.
        {
          intros w y z f.
          let proof d := &closed &w &y &z &f.
          match &d with | inside | c end.
          - ipso (disjoin &inside, _).
          - simpl Container.Contains, List.List_container, List.Contains in &c.
            match &c with | same | later end.
            + leibniz &same in |- *.
              ipso (disjoin &e, _).
            + ipso (disjoin _, &later).
        }
        let proof all := &IH _ (measure.skipping &g &x &rest &s) &closed'.
        match &all with | kept rest' end.
        match &rest' with | listed closure end.
        divide et impera.
        * ipso &kept.
        * divide et impera.
          -- intros v c.
            simpl Container.Contains, List.List_container, List.Contains in &c.
            match &c with | same | later end.
            ++ leibniz &same in |- *.
              ipso (&kept &x &e).
            ++ ipso (&listed &v &later).
          -- ipso &closure.
      + leibniz (searching.visiting &g &x &rest &s &n) in |- *.
        lemma inserted
          : forall (w : &K), Menge.Sorted.test.member w (Menge.Sorted.insert &x &s) = true
              <-> w = &x \/ Menge.Sorted.test.member w &s = true.
        {
          intro w.
          ipso (Menge.Sorted.insertion.membership &x &w &s).
        }
        lemma joined
          : forall (w : &K),
              List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest
              contains_member w
              <-> Menge.Sorted.convert.into.list (successors &x &g) contains_member w
                  \/ &rest contains_member w.
        {
          intro w.
          ipso
            (List.membership.distributivity.over.concatenation &w
              (Menge.Sorted.convert.into.list (successors &x &g)) &rest).
        }
        lemma closed'
          : forall (w : &K) (y : &K),
              Menge.Sorted.test.member w (Menge.Sorted.insert &x &s) = true -> Edge w y &g ->
              Menge.Sorted.test.member y (Menge.Sorted.insert &x &s) = true
              \/ List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest
                  contains_member y.
        {
          intros w y z f.
          modus aequans (&inserted &w), &z |- d.
          match &d with | same | old end.
          - leibniz &same in &f.
            let proof next
              := modus aequans (Menge.Sorted.conversion.membership &y (successors &x &g)), &f.
            ipso (disjoin _, (modus aequans (&joined &y), (disjoin &next, _))).
          - let proof d' := &closed &w &y &old &f.
            match &d' with | inside | c end.
            + ipso (disjoin (modus aequans (&inserted &y), (disjoin _, &inside)), _).
            + simpl Container.Contains, List.List_container, List.Contains in &c.
              match &c with | same | later end.
              * ipso (disjoin (modus aequans (&inserted &y), (disjoin &same, _)), _).
              * ipso (disjoin _, (modus aequans (&joined &y), (disjoin _, &later))).
        }
        let proof all := &IH _ (measure.visiting &g &x &rest &s &n) &closed'.
        match &all with | kept rest' end.
        match &rest' with | listed closure end.
        divide et impera.
        * intros v z.
          ipso (&kept &v (modus aequans (&inserted &v), (disjoin _, &z))).
        * divide et impera.
          -- intros v c.
            simpl Container.Contains, List.List_container, List.Contains in &c.
            match &c with | same | later end.
            ++ leibniz &same in |- *.
              ipso (&kept &x (modus aequans (&inserted &x), (disjoin (refl &x), _))).
            ++ ipso (&listed &v (modus aequans (&joined &v), (disjoin _, &later))).
          -- ipso &closure.
  }
  ipso
    (@WF.recursion (Product (List &K) (Menge.Sorted &compare)) (Induced (<)%n0 (measure &g))
      (fun (q : Product (List &K) (Menge.Sorted &compare)) .
        (forall (w : &K) (y : &K),
          Menge.Sorted.test.member w (Product.second q) = true -> Edge w y &g ->
          Menge.Sorted.test.member y (Product.second q) = true
          \/ Product.first q contains_member y) ->
        (forall (v : &K),
          Menge.Sorted.test.member v (Product.second q) = true ->
          Menge.Sorted.test.member v (search &g q) = true)
        /\ (forall (v : &K),
              Product.first q contains_member v
              -> Menge.Sorted.test.member v (search &g q) = true)
        /\ (forall (w : &K) (y : &K),
              Menge.Sorted.test.member w (search &g q) = true -> Edge w y &g ->
              Menge.Sorted.test.member y (search &g q) = true))
      (WF.induced.preservation (<)%n0 (measure &g) Nat0_less_than_well_founded)
      &step &p).
Qed.

End searching. (* Graph.Directed.searching *)

Module reachability. (* Graph.Directed.reachability *)

(* Graph.Directed.reachability.reflection *)
Theorem reflection
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare),
      Assert (test.reachable u v g) <-> Reachable u v g.
Proof.
  intros K compare lt C u v g.
  lemma nothing
    : forall (w : &K), Menge.Sorted.test.member w (Menge.Sorted.empty &compare) = true -> Falsum.
  {
    intros w z.
    leibniz (Menge.Sorted.emptiness &compare &w) in &z.
    ex &z quodlibet.
  }
  divide et impera.
  - intro h.
    let proof m := modus aequans (Assert.specification (test.reachable &u &v &g)), &h.
    lemma visited
      : forall (w : &K),
          Menge.Sorted.test.member w (Menge.Sorted.empty &compare) = true -> Reachable &u w &g.
    {
      intros w z.
      ex (&nothing &w &z) quodlibet.
    }
    lemma listed
      : forall (w : &K), (List.Cons &u List.Nil) contains_member w -> Reachable &u w &g.
    {
      intros w c.
      simpl Container.Contains, List.List_container, List.Contains in &c.
      match &c with | same | z end.
      - leibniz &same in |- *.
        ipso (Closure.Reflexive.reflexivity &u).
      - ex &z quodlibet.
    }
    ipso
      (searching.soundness &g &u
        (Product.introduction (List.Cons &u List.Nil) (Menge.Sorted.empty &compare))
        &visited &listed &v &m).
  - intro r.
    lemma closed
      : forall (w : &K) (y : &K),
          Menge.Sorted.test.member w (Menge.Sorted.empty &compare) = true -> Edge w y &g ->
          Menge.Sorted.test.member y (Menge.Sorted.empty &compare) = true
          \/ (List.Cons &u List.Nil) contains_member y.
    {
      intros w y z f.
      ex (&nothing &w &z) quodlibet.
    }
    let proof all
      := searching.completeness &g
          (Product.introduction (List.Cons &u List.Nil) (Menge.Sorted.empty &compare)) &closed.
    match &all with | _ rest end.
    match &rest with | listed closure end.
    lemma start : Menge.Sorted.test.member &u (reachable &u &g) = true.
    {
      ipso (&listed &u (disjoin (refl &u), _)).
    }
    lemma along
      : forall (a : &K) (b : &K),
          Closure.Transitive (fun (x : &K) (y : &K) . Edge x y &g) a b ->
          Menge.Sorted.test.member a (reachable &u &g) = true ->
          Menge.Sorted.test.member b (reachable &u &g) = true.
    {
      ipso
        (Closure.Transitive.induction &K (fun (x : &K) (y : &K) . Edge x y &g)
          (fun (a : &K) (b : &K) .
            Menge.Sorted.test.member a (reachable &u &g) = true ->
            Menge.Sorted.test.member b (reachable &u &g) = true)
          (fun (a : &K) (b : &K) (f : Edge a b &g)
              (z : Menge.Sorted.test.member a (reachable &u &g) = true) .
            &closure a b z f)
          (fun (a : &K) (b : &K) (c : &K) (f : Edge a b &g)
              (t : Closure.Transitive (fun (x : &K) (y : &K) . Edge x y &g) b c)
              (IH : Menge.Sorted.test.member b (reachable &u &g) = true ->
                Menge.Sorted.test.member c (reachable &u &g) = true)
              (z : Menge.Sorted.test.member a (reachable &u &g) = true) .
            IH (&closure a b z f))).
    }
    simpl Reachable in &r.
    match &r with | same | path end.
    + leibniz <- &same in |- *.
      ipso (modus aequans (Assert.specification (test.reachable &u &u &g)), &start).
    + ipso
        (modus aequans (Assert.specification (test.reachable &u &v &g)),
          (&along &u &v &path &start)).
Qed.

End reachability. (* Graph.Directed.reachability *)

End Directed. (* Graph.Directed *)

Abbreviation Directed := Directed.T.

End Graph. (* Graph *)

(* A graph finds the instances of a graph, not those of the map it is. *)
#[export] Typeclasses Opaque Graph.Directed.T.

(* A graph contains its vertices, and counts them. *)
Instance Graph_Directed_sized
  : forall {K : Type} {compare : K -> K -> Comparison}, Sized (Graph.Directed compare) :=
  fun (K : Type) (compare : K -> K -> Comparison) .
    ({| Sized.cardinality := @Graph.Directed.count.vertices K compare |}).

Instance Graph_Directed_container
  : forall {K : Type} {compare : K -> K -> Comparison}, Container (Graph.Directed compare) K :=
  fun (K : Type) (compare : K -> K -> Comparison) .
    ({| Container.Contains := @Graph.Directed.Contains K compare |}).

Instance Graph_Directed_Equivalent_equivalence
  : forall {K : Type} {compare : K -> K -> Comparison},
      Equivalence (@Graph.Directed.Equivalent K compare) :=
  fun {K : Type} {compare : K -> K -> Comparison} .
    ({| Equivalence.reflexivity :=
          {| Reflexive.reflexivity := Graph.Directed.equivalence.reflexivity |}
      ; Equivalence.symmetry :=
          {| Symmetric.symmetry := Graph.Directed.equivalence.symmetry |}
      ; Equivalence.transitivity :=
          {| Transitive.transitivity := Graph.Directed.equivalence.transitivity |} |}).
