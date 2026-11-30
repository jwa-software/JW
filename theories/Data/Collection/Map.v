(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Data.Assert.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Collection.List.
From JW Require Import Data.Collection.Tree.
From JW Require Import Data.Comparable.
From JW Require Import Data.Discernible.
From JW Require Import Data.Number.Nat0.
From JW Require Import Data.Option.
From JW Require Import Data.Product.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Tactics.Witness.

Local Unset Elimination Schemes.

Module Map. (* Map *)

(* A map from keys to values kept in the order [cmp] decides on the keys: an
 * AVL tree of pairs of a key and its value, together with the proof that
 * the tree of its keys passes [Tree.Avl.is_valid], so that no key occurs twice.
 *)
Module Sorted. (* Map.Sorted *)

(* The proof is a [Bool] check under [Assert], whose proofs are all equal,
 * so two maps with the same tree are the same map.
 *)
Inductive T {K : Type} (cmp : K -> K -> Comparison) (V : Type) : Type :=
  | introduction
      : forall (t : Tree.Avl (Product K V)),
          Assert (Tree.Avl.is_valid cmp (Tree.Avl.map Product.first t)) -> T cmp V.

(* [K] and [cmp] are read off the proof, [V] off the tree. *)
Arguments introduction {K} {cmp} {V} t p.

Abbreviation Sorted := T.

(* The walks on a tree of pairs, each comparing a key with the first
 * component at every node. Their laws come with them, since the operations
 * of [Map.Sorted] build their proofs from those laws.
 *)
Module tree. (* tree *)

(* [insert] walks the path that the comparison picks and puts the pair at
 * the leaf it ends on, rebalancing each node on the way back up. A pair
 * whose key the tree already holds replaces the pair there.
 *)
(* [forall {K : Type} {V : Type},
 *   (K -> K -> Comparison) -> K -> V -> Tree.Avl (Product K V) -> Tree.Avl (Product K V)]
 *)
Fixpoint insert {K : Type} {V : Type} (cmp : K -> K -> Comparison) (k : K) (v : V)
  (t : Tree.Avl (Product K V)) : Tree.Avl (Product K V) :=
  match t with
  | Tree.Avl.Leaf         => Tree.Avl.node Tree.Avl.Leaf (Product.introduction k v) Tree.Avl.Leaf
  | Tree.Avl.Node l b r h =>
      match cmp k (Product.first b) with
      | Comparison.Lt => Tree.Avl.balance (insert cmp k v l) b r
      | Comparison.Eq => Tree.Avl.Node l (Product.introduction k v) r h
      | Comparison.Gt => Tree.Avl.balance l b (insert cmp k v r)
      end
  end.

(* [remove] walks the path that the comparison picks. Where it finds the
 * key, the node goes and its two subtrees are joined; each node on the way
 * back up is rebalanced.
 *)
(* [forall {K : Type} {V : Type},
 *   (K -> K -> Comparison) -> K -> Tree.Avl (Product K V) -> Tree.Avl (Product K V)]
 *)
Fixpoint remove {K : Type} {V : Type} (cmp : K -> K -> Comparison) (k : K)
  (t : Tree.Avl (Product K V)) : Tree.Avl (Product K V) :=
  match t with
  | Tree.Avl.Leaf         => Tree.Avl.Leaf
  | Tree.Avl.Node l b r _ =>
      match cmp k (Product.first b) with
      | Comparison.Lt => Tree.Avl.balance (remove cmp k l) b r
      | Comparison.Eq => Tree.Avl.join l r
      | Comparison.Gt => Tree.Avl.balance l b (remove cmp k r)
      end
  end.

(* The value at the key, found on the one path the comparison picks. *)
(* [forall {K : Type} {V : Type}, (K -> K -> Comparison) -> K -> Tree.Avl (Product K V) -> Option V] *)
Fixpoint find {K : Type} {V : Type} (cmp : K -> K -> Comparison) (k : K)
  (t : Tree.Avl (Product K V)) : Option V :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node l b r _ =>
      match cmp k (Product.first b) with
      | Comparison.Lt => find cmp k l
      | Comparison.Eq => Some (Product.second b)
      | Comparison.Gt => find cmp k r
      end
  end.

Module insertion. (* tree.insertion *)

(* The keys of the tree after [insert] are the keys before with [Tree.Avl.insert]
 * applied. A replaced pair keeps the key it had, and [C] is what makes the
 * two keys equal.
 *)
(* tree.insertion.projection *)
Theorem projection
  : forall {K : Type} {V : Type} {cmp : K -> K -> Comparison} {lt : K -> K -> Prop},
      Comparable cmp lt ->
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)),
        Tree.Avl.map Product.first (insert cmp k v t) = Tree.Avl.insert cmp k (Tree.Avl.map Product.first t).
Proof.
  intros K V cmp lt C k v t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - simpl insert in |- *.
    leibniz
      (Tree.Avl.mapping.commutation.construction
        Product.first Tree.Avl.Leaf (Product.introduction &k &v) Tree.Avl.Leaf)
      in |- *.
    simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match (&cmp &k (Product.first &b)) with | | | end |- c.
    + leibniz
        (Tree.Avl.mapping.commutation.balancing Product.first (insert &cmp &k &v &l) &b &r), &IHl
        in |- *.
      quod idem est.
    + let proof e
        := modus aequans (Comparable.comparison.equality.specification &k (Product.first &b)), &c.
      simpl in |- *.
      leibniz &e in |- *.
      quod idem est.
    + leibniz
        (Tree.Avl.mapping.commutation.balancing Product.first &l &b (insert &cmp &k &v &r)), &IHr
        in |- *.
      quod idem est.
Qed.

(* tree.insertion.validity *)
Theorem validity
  : forall {K : Type} {V : Type} {cmp : K -> K -> Comparison} {lt : K -> K -> Prop},
      Comparable cmp lt ->
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)),
        Assert (Tree.Avl.is_valid cmp (Tree.Avl.map Product.first t)) ->
        Assert (Tree.Avl.is_valid cmp (Tree.Avl.map Product.first (insert cmp k v t))).
Proof.
  intros K V cmp lt C k v t p.
  leibniz (tree.insertion.projection &C &k &v &t) in |- *.
  let proof parts
    := Biconditional.forward.elimination
        (Tree.Avl.validity.reflection &C (Tree.Avl.map Product.first &t)) &p.
  match &parts with | m rest end.
  match &rest with | b o end.
  ipso
    (Biconditional.backward.elimination
      (Tree.Avl.validity.reflection &C (Tree.Avl.insert &cmp &k (Tree.Avl.map Product.first &t)))
      (conjoin (Tree.Avl.insertion.preservation.measurement &cmp &k (Tree.Avl.map Product.first &t) &m),
        (conjoin (Tree.Avl.insertion.preservation.balance &cmp &k (Tree.Avl.map Product.first &t) &m &b),
          (Tree.Avl.insertion.preservation.order &C &k (Tree.Avl.map Product.first &t) &o)))).
Qed.

(* On a tree whose keys are ordered, the pairs after [insert] are the new
 * pair and those before whose key differs: no other pair has the key.
 *)
(* tree.insertion.membership *)
Theorem membership
  : forall {K : Type} {V : Type} {cmp : K -> K -> Comparison} {lt : K -> K -> Prop},
      Comparable cmp lt ->
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)) (p : Product K V),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first t) ->
        (Tree.Binary.Contains p (Tree.Avl.convert.into.tree (insert cmp k v t))
          <-> p = Product.introduction k v
              \/ (Tree.Binary.Contains p (Tree.Avl.convert.into.tree t) /\ ~ (Product.first p = k))).
Proof.
  intros K V cmp lt C k v t p.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    simpl insert, Tree.Avl.node in |- *.
    simpl in |- *.
    divide et impera.
    + intro d.
      match &d with | f | d' end.
      * ex &f quodlibet.
      * match &d' with | e | f end.
        -- ipso (disjoin &e, _).
        -- ex &f quodlibet.
    + intro d.
      match &d with | e | c end.
      * ipso (disjoin _, (disjoin &e, _)).
      * match &c with | f _ end.
        ex &f quodlibet.
  - intro o.
    match &b with | introduction bk bv end.
    let proof o0 := simpl &o.
    simpl Tree.Avl.Ordered in &o0.
    simpl in &o0.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    modus aequans (Tree.Binary.quantification.all.specification _ _), &al |- below.
    modus aequans (Tree.Binary.quantification.all.specification _ _), &ar |- above.
    simpl in |- *.
    match (&cmp &k &bk) with | | | end |- c.
    + let proof lk := modus aequans (Comparable.comparison.strict.specification &k &bk), &c.
      let proof il := &IHl &ol.
      let proof bm
        := Tree.Avl.balancing.membership (insert &cmp &k &v &l) (Product.introduction &bk &bv) &r &p.
      simpl Tree.Avl.node in &bm.
      simpl in &bm.
      divide et impera.
      * intro x.
        modus aequans &bm, &x |- y.
        match &y with | ci | y' end.
        -- modus aequans &il, &ci |- z.
          match &z with | e | w end.
          ++ ipso (disjoin &e, _).
          ++ match &w with | cl ne end.
              ipso (disjoin _, (conjoin (disjoin &cl, _), &ne)).
        -- match &y' with | eb | cr end.
          ++ lemma ne : ~ (Product.first &p = &k).
              {
                intro e.
                leibniz &eb in &e.
                simpl in &e.
                leibniz &e in &lk.
                ex (Comparable.order.strict.irreflexivity &k &lk) quodlibet.
              }
              ipso (disjoin _, (conjoin (disjoin _, (disjoin &eb, _)), &ne)).
          ++ lemma ne : ~ (Product.first &p = &k).
              {
                intro e.
                let proof ka
                  := &above (Product.first &p)
                      (Tree.Avl.mapping.preservation.membership Product.first &p &r &cr).
                leibniz &e in &ka.
                ex (Comparable.order.strict.asymmetry &k &bk &lk &ka) quodlibet.
              }
              ipso (disjoin _, (conjoin (disjoin _, (disjoin _, &cr)), &ne)).
      * intro x.
        match &x with | e | w end.
        -- modus aequans &il, (disjoin &e, _) |- ci.
          ipso (modus aequans &bm, (disjoin &ci, _)).
        -- match &w with | d ne end.
          match &d with | cl | d' end.
          ++ modus aequans &il, (disjoin _, (conjoin &cl, &ne)) |- ci.
              ipso (modus aequans &bm, (disjoin &ci, _)).
          ++ ipso (modus aequans &bm, (disjoin _, &d')).
    + let proof ek := modus aequans (Comparable.comparison.equality.specification &k &bk), &c.
      leibniz <- &ek in &below, &above |- *.
      simpl in |- *.
      divide et impera.
      * intro x.
        match &x with | cl | x' end.
        -- lemma ne : ~ (Product.first &p = &k).
          {
            intro e.
            let proof kl
              := &below (Product.first &p)
                  (Tree.Avl.mapping.preservation.membership Product.first &p &l &cl).
            leibniz &e in &kl.
            ex (Comparable.order.strict.irreflexivity &k &kl) quodlibet.
          }
          ipso (disjoin _, (conjoin (disjoin &cl, _), &ne)).
        -- match &x' with | e | cr end.
          ++ ipso (disjoin &e, _).
          ++ lemma ne : ~ (Product.first &p = &k).
              {
                intro e.
                let proof ka
                  := &above (Product.first &p)
                      (Tree.Avl.mapping.preservation.membership Product.first &p &r &cr).
                leibniz &e in &ka.
                ex (Comparable.order.strict.irreflexivity &k &ka) quodlibet.
              }
              ipso (disjoin _, (conjoin (disjoin _, (disjoin _, &cr)), &ne)).
      * intro x.
        match &x with | e | w end.
        -- ipso (disjoin _, (disjoin &e, _)).
        -- match &w with | d ne end.
          match &d with | cl | d' end.
          ++ ipso (disjoin &cl, _).
          ++ match &d' with | eb | cr end.
              ** ex (&ne (congru Product.first, &eb)) quodlibet.
              ** ipso (disjoin _, (disjoin _, &cr)).
    + let proof gk
        := modus aequans (Comparable.comparison.strict.transposition.specification &k &bk), &c.
      let proof ir := &IHr &or.
      let proof bm
        := Tree.Avl.balancing.membership &l (Product.introduction &bk &bv) (insert &cmp &k &v &r) &p.
      simpl Tree.Avl.node in &bm.
      simpl in &bm.
      divide et impera.
      * intro x.
        modus aequans &bm, &x |- y.
        match &y with | cl | y' end.
        -- lemma ne : ~ (Product.first &p = &k).
          {
            intro e.
            let proof kl
              := &below (Product.first &p)
                  (Tree.Avl.mapping.preservation.membership Product.first &p &l &cl).
            leibniz &e in &kl.
            ex (Comparable.order.strict.asymmetry &bk &k &gk &kl) quodlibet.
          }
          ipso (disjoin _, (conjoin (disjoin &cl, _), &ne)).
        -- match &y' with | eb | ci end.
          ++ lemma ne : ~ (Product.first &p = &k).
              {
                intro e.
                leibniz &eb in &e.
                simpl in &e.
                leibniz &e in &gk.
                ex (Comparable.order.strict.irreflexivity &k &gk) quodlibet.
              }
              ipso (disjoin _, (conjoin (disjoin _, (disjoin &eb, _)), &ne)).
          ++ modus aequans &ir, &ci |- z.
              match &z with | e | w end.
              ** ipso (disjoin &e, _).
              ** match &w with | cr ne end.
                ipso (disjoin _, (conjoin (disjoin _, (disjoin _, &cr)), &ne)).
      * intro x.
        match &x with | e | w end.
        -- modus aequans &ir, (disjoin &e, _) |- ci.
          ipso (modus aequans &bm, (disjoin _, (disjoin _, &ci))).
        -- match &w with | d ne end.
          match &d with | cl | d' end.
          ++ ipso (modus aequans &bm, (disjoin &cl, _)).
          ++ match &d' with | eb | cr end.
              ** ipso (modus aequans &bm, (disjoin _, (disjoin &eb, _))).
              ** modus aequans &ir, (disjoin _, (conjoin &cr, &ne)) |- ci.
                ipso (modus aequans &bm, (disjoin _, (disjoin _, &ci))).
Qed.

End insertion. (* tree.insertion *)

Module removal. (* tree.removal *)

(* tree.removal.projection *)
Theorem projection
  : forall {K : Type} {V : Type} (cmp : K -> K -> Comparison) (k : K) (t : Tree.Avl (Product K V)),
      Tree.Avl.map Product.first (remove cmp k t) = Tree.Avl.remove cmp k (Tree.Avl.map Product.first t).
Proof.
  intros K V cmp k t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match (&cmp &k (Product.first &b)) with | | | end.
    + leibniz
        (Tree.Avl.mapping.commutation.balancing Product.first (remove &cmp &k &l) &b &r), &IHl
        in |- *.
      quod idem est.
    + ipso (Tree.Avl.mapping.commutation.joining Product.first &l &r).
    + leibniz
        (Tree.Avl.mapping.commutation.balancing Product.first &l &b (remove &cmp &k &r)), &IHr
        in |- *.
      quod idem est.
Qed.

(* tree.removal.validity *)
Theorem validity
  : forall {K : Type} {V : Type} {cmp : K -> K -> Comparison} {lt : K -> K -> Prop},
      Comparable cmp lt ->
      forall (k : K) (t : Tree.Avl (Product K V)),
        Assert (Tree.Avl.is_valid cmp (Tree.Avl.map Product.first t)) ->
        Assert (Tree.Avl.is_valid cmp (Tree.Avl.map Product.first (remove cmp k t))).
Proof.
  intros K V cmp lt C k t p.
  leibniz (tree.removal.projection &cmp &k &t) in |- *.
  let proof parts
    := Biconditional.forward.elimination
        (Tree.Avl.validity.reflection &C (Tree.Avl.map Product.first &t)) &p.
  match &parts with | m rest end.
  match &rest with | b o end.
  ipso
    (Biconditional.backward.elimination
      (Tree.Avl.validity.reflection &C (Tree.Avl.remove &cmp &k (Tree.Avl.map Product.first &t)))
      (conjoin (Tree.Avl.removal.preservation.measurement &cmp &k (Tree.Avl.map Product.first &t) &m),
        (conjoin (Tree.Avl.removal.preservation.balance &cmp &k (Tree.Avl.map Product.first &t) &m &b),
          (Tree.Avl.removal.preservation.order &C &k (Tree.Avl.map Product.first &t) &o)))).
Qed.

(* On a tree whose keys are ordered, the pairs after [remove] are those
 * before whose key differs: no other pair had the key.
 *)
(* tree.removal.membership *)
Theorem membership
  : forall {K : Type} {V : Type} {cmp : K -> K -> Comparison} {lt : K -> K -> Prop},
      Comparable cmp lt ->
      forall (k : K) (t : Tree.Avl (Product K V)) (p : Product K V),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first t) ->
        (Tree.Binary.Contains p (Tree.Avl.convert.into.tree (remove cmp k t))
          <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree t) /\ ~ (Product.first p = k)).
Proof.
  intros K V cmp lt C k t p.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    simpl in |- *.
    divide et impera.
    + intro f.
      ex &f quodlibet.
    + intro w.
      match &w with | f _ end.
      ex &f quodlibet.
  - intro o.
    match &b with | introduction bk bv end.
    let proof o0 := simpl &o.
    simpl Tree.Avl.Ordered in &o0.
    simpl in &o0.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    modus aequans (Tree.Binary.quantification.all.specification _ _), &al |- below.
    modus aequans (Tree.Binary.quantification.all.specification _ _), &ar |- above.
    simpl in |- *.
    match (&cmp &k &bk) with | | | end |- c.
    + let proof lk := modus aequans (Comparable.comparison.strict.specification &k &bk), &c.
      let proof il := &IHl &ol.
      let proof bm
        := Tree.Avl.balancing.membership (remove &cmp &k &l) (Product.introduction &bk &bv) &r &p.
      simpl Tree.Avl.node in &bm.
      simpl in &bm.
      divide et impera.
      * intro x.
        modus aequans &bm, &x |- y.
        match &y with | ci | y' end.
        -- modus aequans &il, &ci |- z.
          match &z with | cl ne end.
          ipso (conjoin (disjoin &cl, _), &ne).
        -- match &y' with | eb | cr end.
          ++ lemma ne : ~ (Product.first &p = &k).
              {
                intro e.
                leibniz &eb in &e.
                simpl in &e.
                leibniz &e in &lk.
                ex (Comparable.order.strict.irreflexivity &k &lk) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin &eb, _)), &ne).
          ++ lemma ne : ~ (Product.first &p = &k).
              {
                intro e.
                let proof ka
                  := &above (Product.first &p)
                      (Tree.Avl.mapping.preservation.membership Product.first &p &r &cr).
                leibniz &e in &ka.
                ex (Comparable.order.strict.asymmetry &k &bk &lk &ka) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin _, &cr)), &ne).
      * intro x.
        match &x with | d ne end.
        match &d with | cl | d' end.
        -- modus aequans &il, (conjoin &cl, &ne) |- ci.
          ipso (modus aequans &bm, (disjoin &ci, _)).
        -- ipso (modus aequans &bm, (disjoin _, &d')).
    + let proof ek := modus aequans (Comparable.comparison.equality.specification &k &bk), &c.
      leibniz <- &ek in &below, &above |- *.
      let proof jm := Tree.Avl.joining.membership &l &r &p.
      divide et impera.
      * intro x.
        modus aequans &jm, &x |- y.
        match &y with | cl | cr end.
        -- lemma ne : ~ (Product.first &p = &k).
          {
            intro e.
            let proof kl
              := &below (Product.first &p)
                  (Tree.Avl.mapping.preservation.membership Product.first &p &l &cl).
            leibniz &e in &kl.
            ex (Comparable.order.strict.irreflexivity &k &kl) quodlibet.
          }
          ipso (conjoin (disjoin &cl, _), &ne).
        -- lemma ne : ~ (Product.first &p = &k).
          {
            intro e.
            let proof ka
              := &above (Product.first &p)
                  (Tree.Avl.mapping.preservation.membership Product.first &p &r &cr).
            leibniz &e in &ka.
            ex (Comparable.order.strict.irreflexivity &k &ka) quodlibet.
          }
          ipso (conjoin (disjoin _, (disjoin _, &cr)), &ne).
      * intro x.
        match &x with | d ne end.
        match &d with | cl | d' end.
        -- ipso (modus aequans &jm, (disjoin &cl, _)).
        -- match &d' with | eb | cr end.
          ++ ex (&ne (congru Product.first, &eb)) quodlibet.
          ++ ipso (modus aequans &jm, (disjoin _, &cr)).
    + let proof gk
        := modus aequans (Comparable.comparison.strict.transposition.specification &k &bk), &c.
      let proof ir := &IHr &or.
      let proof bm
        := Tree.Avl.balancing.membership &l (Product.introduction &bk &bv) (remove &cmp &k &r) &p.
      simpl Tree.Avl.node in &bm.
      simpl in &bm.
      divide et impera.
      * intro x.
        modus aequans &bm, &x |- y.
        match &y with | cl | y' end.
        -- lemma ne : ~ (Product.first &p = &k).
          {
            intro e.
            let proof kl
              := &below (Product.first &p)
                  (Tree.Avl.mapping.preservation.membership Product.first &p &l &cl).
            leibniz &e in &kl.
            ex (Comparable.order.strict.asymmetry &bk &k &gk &kl) quodlibet.
          }
          ipso (conjoin (disjoin &cl, _), &ne).
        -- match &y' with | eb | ci end.
          ++ lemma ne : ~ (Product.first &p = &k).
              {
                intro e.
                leibniz &eb in &e.
                simpl in &e.
                leibniz &e in &gk.
                ex (Comparable.order.strict.irreflexivity &k &gk) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin &eb, _)), &ne).
          ++ modus aequans &ir, &ci |- z.
              match &z with | cr ne end.
              ipso (conjoin (disjoin _, (disjoin _, &cr)), &ne).
      * intro x.
        match &x with | d ne end.
        match &d with | cl | d' end.
        -- ipso (modus aequans &bm, (disjoin &cl, _)).
        -- match &d' with | eb | cr end.
          ++ ipso (modus aequans &bm, (disjoin _, (disjoin &eb, _))).
          ++ modus aequans &ir, (conjoin &cr, &ne) |- ci.
              ipso (modus aequans &bm, (disjoin _, (disjoin _, &ci))).
Qed.

End removal. (* tree.removal *)

Module search. (* tree.search *)

(* On a tree whose keys are ordered, [find] answers the membership of the
 * pair: the path the comparison picks is the only place the key can be.
 *)
(* tree.search.specification *)
Theorem specification
  : forall {K : Type} {V : Type} {cmp : K -> K -> Comparison} {lt : K -> K -> Prop},
      Comparable cmp lt ->
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first t) ->
        (find cmp k t = Some v
          <-> Tree.Binary.Contains (Product.introduction k v) (Tree.Avl.convert.into.tree t)).
Proof.
  intros K V cmp lt C k v t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    simpl in |- *.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro c.
      ex &c quodlibet.
  - intro o.
    match &b with | introduction bk bv end.
    let proof o0 := simpl &o.
    simpl Tree.Avl.Ordered in &o0.
    simpl in &o0.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&cmp &k &bk) with | | | end |- c.
    + modus aequans (Tree.Binary.quantification.all.specification _ _), &ar |- above.
      let proof lk := modus aequans (Comparable.comparison.strict.specification &k &bk), &c.
      divide et impera.
      * intro e.
        ipso (disjoin (modus aequans (&IHl &ol), &e), _).
      * intro d.
        match &d with | cl | d' end.
        -- ipso (modus aequans (&IHl &ol), &cl).
        -- match &d' with | eb | cr end.
          ++ let proof ek : &k = &bk := congru Product.first, &eb.
              leibniz &ek in &lk.
              ex (Comparable.order.strict.irreflexivity &bk &lk) quodlibet.
          ++ let proof gk
                := &above &k
                    (Tree.Avl.mapping.preservation.membership
                      Product.first (Product.introduction &k &v) &r &cr).
              ex (Comparable.order.strict.asymmetry &k &bk &lk &gk) quodlibet.
    + let proof ek := modus aequans (Comparable.comparison.equality.specification &k &bk), &c.
      leibniz <- &ek in &al, &ar |- *.
      modus aequans (Tree.Binary.quantification.all.specification _ _), &al |- below.
      modus aequans (Tree.Binary.quantification.all.specification _ _), &ar |- above.
      divide et impera.
      * intro s.
        let proof ev := Option.some.injectivity &s.
        leibniz &ev in |- *.
        ipso (disjoin _, (disjoin (Identity.reflexivity _), _)).
      * intro d.
        match &d with | cl | d' end.
        -- let proof lk
            := &below &k
                (Tree.Avl.mapping.preservation.membership
                  Product.first (Product.introduction &k &v) &l &cl).
          ex (Comparable.order.strict.irreflexivity &k &lk) quodlibet.
        -- match &d' with | eb | cr end.
          ++ let proof ev : &v = &bv := congru Product.second, &eb.
              leibniz &ev in |- *.
              quod idem est.
          ++ let proof gk
                := &above &k
                    (Tree.Avl.mapping.preservation.membership
                      Product.first (Product.introduction &k &v) &r &cr).
              ex (Comparable.order.strict.irreflexivity &k &gk) quodlibet.
    + modus aequans (Tree.Binary.quantification.all.specification _ _), &al |- below.
      let proof gk
        := modus aequans (Comparable.comparison.strict.transposition.specification &k &bk), &c.
      divide et impera.
      * intro e.
        ipso (disjoin _, (disjoin _, (modus aequans (&IHr &or), &e))).
      * intro d.
        match &d with | cl | d' end.
        -- let proof lk
            := &below &k
                (Tree.Avl.mapping.preservation.membership
                  Product.first (Product.introduction &k &v) &l &cl).
          ex (Comparable.order.strict.asymmetry &bk &k &gk &lk) quodlibet.
        -- match &d' with | eb | cr end.
          ++ let proof ek : &k = &bk := congru Product.first, &eb.
              leibniz &ek in &gk.
              ex (Comparable.order.strict.irreflexivity &bk &gk) quodlibet.
          ++ ipso (modus aequans (&IHr &or), &cr).
Qed.

End search. (* tree.search *)

Module mapping. (* tree.mapping *)

(* A function applied to the values leaves the keys as they are. *)
(* tree.mapping.projection *)
Theorem projection
  : forall {K : Type} {V : Type} {W : Type} (f : V -> W) (t : Tree.Avl (Product K V)),
      Tree.Avl.map Product.first (Tree.Avl.map (Product.map_second f) t) = Tree.Avl.map Product.first t.
Proof.
  intros K V W f t.
  lemma same
    : forall (p : Product &K &V), Product.first (Product.map_second &f p) = Product.first p.
  {
    intro p.
    match &p with | introduction a b end.
    simpl in |- *.
    quod idem est.
  }
  leibniz (Tree.Avl.mapping.composition (Product.map_second &f) Product.first &t) in |- *.
  ipso
    (Tree.Avl.mapping.extensionality
      (fun (p : Product &K &V) . Product.first (Product.map_second &f p)) Product.first &t
      &same).
Qed.

(* tree.mapping.validity *)
Theorem validity
  : forall {K : Type} {V : Type} {W : Type} (cmp : K -> K -> Comparison) (f : V -> W)
      (t : Tree.Avl (Product K V)),
      Assert (Tree.Avl.is_valid cmp (Tree.Avl.map Product.first t)) ->
      Assert (Tree.Avl.is_valid cmp (Tree.Avl.map Product.first (Tree.Avl.map (Product.map_second f) t))).
Proof.
  intros K V W cmp f t p.
  leibniz (tree.mapping.projection &f &t) in |- *.
  ipso &p.
Qed.

End mapping. (* tree.mapping *)

End tree. (* tree *)

(* The map with no key. The check computes to [true] on a leaf, so
 * [Verum]'s proof [I] is its proof.
 *)
(* [forall {K : Type} (cmp : K -> K -> Comparison) {V : Type}, Sorted cmp V] *)
Definition empty := fun {K : Type} (cmp : K -> K -> Comparison) {V : Type} .
  @Map.Sorted.introduction K cmp V Tree.Avl.Leaf I.

(* [tree.insert], with the proof from [tree.insertion.validity]. Keeping the
 * order needs [cmp] to decide a strict order, so [insert] takes that fact as
 * an instance.
 *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop},
 *   Comparable cmp lt -> K -> V -> Sorted cmp V -> Sorted cmp V]
 *)
Definition insert
  := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (k : K) (v : V) (m : Sorted cmp V) .
  match m with
  | Map.Sorted.introduction t p =>
      Map.Sorted.introduction (tree.insert cmp k v t) (tree.insertion.validity C k v t p)
  end.

(* [tree.remove], with the proof from [tree.removal.validity]; it takes the
 * fact that [cmp] decides a strict order as [insert] does.
 *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop},
 *   Comparable cmp lt -> K -> Sorted cmp V -> Sorted cmp V]
 *)
Definition remove
  := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (k : K) (m : Sorted cmp V) .
  match m with
  | Map.Sorted.introduction t p =>
      Map.Sorted.introduction (tree.remove cmp k t) (tree.removal.validity C k t p)
  end.

Module convert. (* convert *)

Module into. (* convert.into *)

(* The tree inside. *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type},
 *   Sorted cmp V -> Tree.Avl (Product K V)]
 *)
Definition avl := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} (m : Sorted cmp V) .
  match m with
  | Map.Sorted.introduction t _ => t
  end.

(* The pairs in the order of their keys. *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type},
 *   Sorted cmp V -> List (Product K V)]
 *)
Definition list := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} (m : Sorted cmp V) .
  Tree.Binary.convert.into.list (Tree.Avl.convert.into.tree (convert.into.avl m)).

End into. (* convert.into *)

Module from. (* convert.from *)

(* The pairs of [l] inserted from the left, so that of two pairs with one
 * key the later one stands.
 *)
(* [forall {K : Type} (cmp : K -> K -> Comparison) {V : Type} {lt : K -> K -> Prop},
 *   Comparable cmp lt -> List (Product K V) -> Sorted cmp V]
 *)
Definition list
  := fun {K : Type} (cmp : K -> K -> Comparison) {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (l : List (Product K V)) .
  List.fold_left
    (fun (m : Sorted cmp V) (p : Product K V) . insert (Product.first p) (Product.second p) m)
    (empty cmp) l.

End from. (* convert.from *)

End convert. (* convert *)

(* The search of [tree.find] on the tree inside; it needs no proof. *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type}, K -> Sorted cmp V -> Option V] *)
Definition find := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} (k : K)
                    (m : Sorted cmp V) .
  tree.find cmp k (convert.into.avl m).

(* Whether [find] finds a value at the key. *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type}, K -> Sorted cmp V -> Bool] *)
Definition contains := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} (k : K)
                        (m : Sorted cmp V) .
  match find k m with
  | None   => false
  | Some _ => true
  end.

(* The number of keys. *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type}, Sorted cmp V -> Nat0] *)
Definition size := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} (m : Sorted cmp V) .
  Tree.Binary.size (Tree.Avl.convert.into.tree (convert.into.avl m)).

(* The keys in increasing order. *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type}, Sorted cmp V -> List K] *)
Definition keys := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} (m : Sorted cmp V) .
  List.map Product.first (convert.into.list m).

(* The values in the order of their keys. *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type}, Sorted cmp V -> List V] *)
Definition values := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} (m : Sorted cmp V) .
  List.map Product.second (convert.into.list m).

(* [f] applied to each key and its value in the order of the keys, the
 * accumulator first, as [List.fold_left] takes it.
 *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {B : Type},
 *   (B -> K -> V -> B) -> B -> Sorted cmp V -> B]
 *)
Definition fold := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} {B : Type}
                    (f : B -> K -> V -> B) (z : B) (m : Sorted cmp V) .
  List.fold_left
    (fun (acc : B) (p : Product K V) . f acc (Product.first p) (Product.second p))
    z (convert.into.list m).

(* [f] applied to every value, the keys left as they are, with the proof
 * from [tree.mapping.validity].
 *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {W : Type},
 *   (V -> W) -> Sorted cmp V -> Sorted cmp W]
 *)
Definition map := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} {W : Type}
                    (f : V -> W) (m : Sorted cmp V) .
  match m with
  | Map.Sorted.introduction t p =>
      Map.Sorted.introduction (Tree.Avl.map (Product.map_second f) t) (tree.mapping.validity cmp f t p)
  end.

(* The pairs whose key and value pass [p]: [m] with the key of every other
 * pair removed.
 *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop},
 *   Comparable cmp lt -> (K -> V -> Bool) -> Sorted cmp V -> Sorted cmp V]
 *)
Definition filter
  := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (p : K -> V -> Bool) (m : Sorted cmp V) .
  fold
    (fun (acc : Sorted cmp V) (k : K) (v : V) .
      match p k v with
      | true  => acc
      | false => remove k acc
      end)
    m m.

(* The same tree inside: two maps of the same pairs in trees of two shapes
 * are two values.
 *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type},
 *   (Product K V -> Product K V -> Bool) -> Sorted cmp V -> Sorted cmp V -> Bool]
 *)
Definition test := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type}
                    (tester : Product K V -> Product K V -> Bool)
                    (m1 : Sorted cmp V) (m2 : Sorted cmp V) .
  Tree.Avl.test tester (convert.into.avl m1) (convert.into.avl m2).

(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type},
 *   Sorted cmp V -> Sorted cmp V -> Bool]
 *)
Abbreviation equivalent := Discernible.equivalent.

(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type},
 *   Sorted cmp V -> Sorted cmp V -> Bool]
 *)
Abbreviation discern := Discernible.discern.

(* The keys of every map are ordered, read off its proof. *)
(* order *)
Theorem order
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (m : Sorted cmp V),
      Tree.Avl.Ordered lt (Tree.Avl.map Product.first (convert.into.avl m)).
Proof.
  intros K cmp V lt C m.
  match &m with | introduction t p end.
  let proof parts
    := Biconditional.forward.elimination
        (Tree.Avl.validity.reflection &C (Tree.Avl.map Product.first &t)) &p.
  match &parts with | _ rest end.
  match &rest with | _ o end.
  ipso &o.
Qed.

(* emptiness *)
Theorem emptiness
  : forall {K : Type} (cmp : K -> K -> Comparison) (V : Type) (k : K),
      find k (@empty K cmp V) = None.
Proof.
  intros K cmp V k.
  simpl find, convert.into.avl, empty in |- *.
  simpl in |- *.
  quod idem est.
Qed.

Module membership. (* membership *)

(* [contains] walks the pairs, and its answer is the search for the key in
 * the tree of the keys.
 *)
(* membership.projection *)
Theorem projection
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} (k : K) (m : Sorted cmp V),
      contains k m = Tree.Avl.contains cmp k (Tree.Avl.map Product.first (convert.into.avl m)).
Proof.
  intros K cmp V k m.
  match &m with | introduction t p end.
  simpl contains, find, convert.into.avl in |- *.
  rm &p.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match (&cmp &k (Product.first &b)) with | | | end.
    + ipso &IHl.
    + quod idem est.
    + ipso &IHr.
Qed.

(* membership.specification *)
Theorem specification
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} (k : K) (m : Sorted cmp V),
      contains k m = true <-> (forsome (v : V), find k m = Some v).
Proof.
  intros K cmp V k m.
  simpl contains in |- *.
  match (find &k &m) with | | w end.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro x.
      match &x with | introduction w e end.
      ex &e quodlibet.
  - divide et impera.
    + intro e.
      exists &w.
      quod idem est.
    + intro x.
      quod idem est.
Qed.

End membership. (* membership *)

Module insertion. (* insertion *)

(* insertion.retrieval *)
Theorem retrieval
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (k : K) (v : V) (m : Sorted cmp V),
      find k (insert k v m) = Some v.
Proof.
  intros K cmp V lt C k v m.
  match &m with | introduction t p end.
  let proof o : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first &t) := order (Map.Sorted.introduction &t &p).
  let proof o'
    : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first (tree.insert &cmp &k &v &t))
    := order (insert &k &v (Map.Sorted.introduction &t &p)).
  simpl find, insert, convert.into.avl in |- *.
  modus aequans
    (tree.insertion.membership &C &k &v &t (Product.introduction &k &v) &o),
    (disjoin (Identity.reflexivity _), _) |- ci.
  ipso
    (modus aequans (tree.search.specification &C &k &v (tree.insert &cmp &k &v &t) &o'), &ci).
Qed.

(* insertion.independence *)
Theorem independence
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (j : K) (k : K) (v : V) (m : Sorted cmp V),
      ~ (j = k) -> find j (insert k v m) = find j m.
Proof.
  intros K cmp V lt C j k v m ne.
  match &m with | introduction t p end.
  let proof o : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first &t) := order (Map.Sorted.introduction &t &p).
  let proof o'
    : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first (tree.insert &cmp &k &v &t))
    := order (insert &k &v (Map.Sorted.introduction &t &p)).
  simpl find, insert, convert.into.avl in |- *.
  match (tree.find &cmp &j &t) with | | w end |- e.
  - match (tree.find &cmp &j (tree.insert &cmp &k &v &t)) with | | w end |- e'.
    + quod idem est.
    + modus aequans
        (tree.search.specification &C &j &w (tree.insert &cmp &k &v &t) &o'), &e' |- ci.
      modus aequans (tree.insertion.membership &C &k &v &t (Product.introduction &j &w) &o), &ci
        |- z.
      match &z with | eq | x end.
      * ex (&ne (congru Product.first, &eq)) quodlibet.
      * match &x with | cj _ end.
        modus aequans (tree.search.specification &C &j &w &t &o), &cj |- f.
        ex (trans (symm &e), &f) quodlibet.
  - modus aequans (tree.search.specification &C &j &w &t &o), &e |- cj.
    modus aequans
      (tree.insertion.membership &C &k &v &t (Product.introduction &j &w) &o),
      (disjoin _, (conjoin &cj, &ne)) |- ci.
    ipso
      (modus aequans (tree.search.specification &C &j &w (tree.insert &cmp &k &v &t) &o'), &ci).
Qed.

Module size. (* insertion.size *)

(* insertion.size.growth *)
Theorem growth
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (k : K) (v : V) (m : Sorted cmp V),
      contains k m = false -> size (insert k v m) = (++ (size m))%n0.
Proof.
  intros K cmp V lt C k v m e.
  leibniz (membership.projection &k &m) in &e.
  match &m with | introduction t p end.
  simpl convert.into.avl in &e.
  simpl size, insert, convert.into.avl in |- *.
  leibniz
    <- (Tree.Avl.mapping.preservation.size Product.first (tree.insert &cmp &k &v &t)),
    <- (Tree.Avl.mapping.preservation.size Product.first &t),
    (tree.insertion.projection &C &k &v &t)
    in |- *.
  ipso (Tree.Avl.insertion.size.growth &cmp &k (Tree.Avl.map Product.first &t) &e).
Qed.

(* insertion.size.invariance *)
Theorem invariance
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (k : K) (v : V) (m : Sorted cmp V),
      contains k m = true -> size (insert k v m) = size m.
Proof.
  intros K cmp V lt C k v m e.
  leibniz (membership.projection &k &m) in &e.
  match &m with | introduction t p end.
  simpl convert.into.avl in &e.
  simpl size, insert, convert.into.avl in |- *.
  leibniz
    <- (Tree.Avl.mapping.preservation.size Product.first (tree.insert &cmp &k &v &t)),
    <- (Tree.Avl.mapping.preservation.size Product.first &t),
    (tree.insertion.projection &C &k &v &t)
    in |- *.
  ipso (Tree.Avl.insertion.size.invariance &cmp &k (Tree.Avl.map Product.first &t) &e).
Qed.

End size. (* insertion.size *)

End insertion. (* insertion *)

Module removal. (* removal *)

(* removal.absence *)
Theorem absence
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (k : K) (m : Sorted cmp V),
      find k (remove k m) = None.
Proof.
  intros K cmp V lt C k m.
  match &m with | introduction t p end.
  let proof o : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first &t) := order (Map.Sorted.introduction &t &p).
  let proof o'
    : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first (tree.remove &cmp &k &t))
    := order (remove &k (Map.Sorted.introduction &t &p)).
  simpl find, remove, convert.into.avl in |- *.
  match (tree.find &cmp &k (tree.remove &cmp &k &t)) with | | w end |- e.
  - quod idem est.
  - modus aequans (tree.search.specification &C &k &w (tree.remove &cmp &k &t) &o'), &e |- ci.
    modus aequans (tree.removal.membership &C &k &t (Product.introduction &k &w) &o), &ci |- z.
    match &z with | _ ne end.
    ex (&ne (Identity.reflexivity &k)) quodlibet.
Qed.

(* removal.independence *)
Theorem independence
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (j : K) (k : K) (m : Sorted cmp V),
      ~ (j = k) -> find j (remove k m) = find j m.
Proof.
  intros K cmp V lt C j k m ne.
  match &m with | introduction t p end.
  let proof o : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first &t) := order (Map.Sorted.introduction &t &p).
  let proof o'
    : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first (tree.remove &cmp &k &t))
    := order (remove &k (Map.Sorted.introduction &t &p)).
  simpl find, remove, convert.into.avl in |- *.
  match (tree.find &cmp &j &t) with | | w end |- e.
  - match (tree.find &cmp &j (tree.remove &cmp &k &t)) with | | w end |- e'.
    + quod idem est.
    + modus aequans (tree.search.specification &C &j &w (tree.remove &cmp &k &t) &o'), &e'
        |- ci.
      modus aequans (tree.removal.membership &C &k &t (Product.introduction &j &w) &o), &ci
        |- z.
      match &z with | cj _ end.
      modus aequans (tree.search.specification &C &j &w &t &o), &cj |- f.
      ex (trans (symm &e), &f) quodlibet.
  - modus aequans (tree.search.specification &C &j &w &t &o), &e |- cj.
    modus aequans
      (tree.removal.membership &C &k &t (Product.introduction &j &w) &o), (conjoin &cj, &ne)
      |- ci.
    ipso
      (modus aequans (tree.search.specification &C &j &w (tree.remove &cmp &k &t) &o'), &ci).
Qed.

Module size. (* removal.size *)

(* removal.size.shrinkage *)
Theorem shrinkage
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (k : K) (m : Sorted cmp V),
      contains k m = true -> (++ (size (remove k m)))%n0 = size m.
Proof.
  intros K cmp V lt C k m e.
  leibniz (membership.projection &k &m) in &e.
  match &m with | introduction t p end.
  simpl convert.into.avl in &e.
  simpl size, remove, convert.into.avl in |- *.
  leibniz
    <- (Tree.Avl.mapping.preservation.size Product.first (tree.remove &cmp &k &t)),
    <- (Tree.Avl.mapping.preservation.size Product.first &t),
    (tree.removal.projection &cmp &k &t)
    in |- *.
  ipso (Tree.Avl.removal.size.shrinkage &cmp &k (Tree.Avl.map Product.first &t) &e).
Qed.

(* removal.size.invariance *)
Theorem invariance
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (k : K) (m : Sorted cmp V),
      contains k m = false -> size (remove k m) = size m.
Proof.
  intros K cmp V lt C k m e.
  leibniz (membership.projection &k &m) in &e.
  match &m with | introduction t p end.
  simpl convert.into.avl in &e.
  simpl size, remove, convert.into.avl in |- *.
  leibniz
    <- (Tree.Avl.mapping.preservation.size Product.first (tree.remove &cmp &k &t)),
    <- (Tree.Avl.mapping.preservation.size Product.first &t),
    (tree.removal.projection &cmp &k &t)
    in |- *.
  ipso (Tree.Avl.removal.size.invariance &cmp &k (Tree.Avl.map Product.first &t) &e).
Qed.

End size. (* removal.size *)

End removal. (* removal *)

Module conversion. (* conversion *)

(* conversion.injectivity *)
Theorem injectivity
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type}
      (m1 : Sorted cmp V) (m2 : Sorted cmp V),
      convert.into.avl m1 = convert.into.avl m2 -> m1 = m2.
Proof.
  intros K cmp V m1 m2.
  match &m1 with | introduction t1 p1 end.
  match &m2 with | introduction t2 p2 end.
  simpl convert.into.avl in |- *.
  intro e.
  extro &p2.
  match &e with end.
  intro p2.
  ipso (congru (Map.Sorted.introduction &t1), (Assert.uniqueness _ &p1 &p2)).
Qed.

(* conversion.size *)
Theorem size
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} (m : Sorted cmp V),
      (|| convert.into.list m ||)%list = size m.
Proof.
  intros K cmp V m.
  match &m with | introduction t p end.
  ipso (Tree.Binary.conversion.size (Tree.Avl.convert.into.tree &t)).
Qed.

(* The pairs come in increasing order of their keys, the order of the tree
 * of the keys carried over by [Product.first].
 *)
(* conversion.order *)
Theorem order
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (m : Sorted cmp V),
      List.Sorted
        (fun (p : Product K V) (q : Product K V) .
          Comparable.lt cmp (Product.first p) (Product.first q))
        (convert.into.list m).
Proof.
  intros K cmp V lt C m.
  match &m with | introduction t p end.
  let proof o : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first &t) := order (Map.Sorted.introduction &t &p).
  simpl Tree.Avl.Ordered in &o.
  leibniz (Tree.Avl.mapping.commutation.conversion.tree Product.first &t) in &o.
  let proof s
    := Tree.Bst.order.sortedness &C (Tree.Binary.map Product.first (Tree.Avl.convert.into.tree &t)) &o.
  leibniz (Tree.Binary.conversion.mapping Product.first (Tree.Avl.convert.into.tree &t)) in &s.
  simpl convert.into.list, convert.into.avl in |- *.
  ipso
    (modus aequans
      (List.sortedness.mapping
        (Comparable.lt &cmp) Product.first
        (Tree.Binary.convert.into.list (Tree.Avl.convert.into.tree &t))),
      &s).
Qed.

(* The search finds a value exactly where the tree holds the pair, since the
 * tree of the keys is ordered, and the tree's pairs are those of its list.
 *)
(* conversion.retrieval *)
Theorem retrieval
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (k : K) (v : V) (m : Sorted cmp V),
      find k m = Some v <-> (convert.into.list m contains_member (Product.introduction k v))%list.
Proof.
  intros K cmp V lt C k v m.
  let proof o
    : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first (convert.into.avl &m)) := Map.Sorted.order &m.
  let proof found := tree.search.specification &C &k &v (convert.into.avl &m) &o.
  let proof listed
    := Tree.Binary.conversion.membership
        (Product.introduction &k &v) (Tree.Avl.convert.into.tree (convert.into.avl &m)).
  ipso (Biconditional.transitivity &found &listed).
Qed.

Module list. (* conversion.list *)

(* conversion.list.emptiness *)
Theorem emptiness
  : forall {K : Type} (cmp : K -> K -> Comparison) (V : Type) {lt : K -> K -> Prop}
      {C : Comparable cmp lt},
      @convert.from.list K cmp V lt C []%list = empty cmp.
Proof.
  intros K cmp V lt C.
  simpl convert.from.list in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* The last pair of the list is inserted last. *)
(* conversion.list.appending *)
Theorem appending
  : forall {K : Type} (cmp : K -> K -> Comparison) {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (l : List (Product K V)) (p : Product K V),
      convert.from.list cmp (List.append l p)
      = insert (Product.first p) (Product.second p) (convert.from.list cmp l).
Proof.
  intros K cmp V lt C l p.
  simpl convert.from.list in |- *.
  leibniz
    (List.appending.specification &l &p),
    (List.folding.left.composition.over.concatenation
      (fun (m : Sorted &cmp &V) (q : Product &K &V) .
        insert (Product.first q) (Product.second q) m)
      (empty &cmp) &l (&p :: [])%list)
    in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* conversion.list.retrieval *)
Theorem retrieval
  : forall {K : Type} (cmp : K -> K -> Comparison) {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (l : List (Product K V)) (k : K) (v : V),
      find k (convert.from.list cmp (List.append l (Product.introduction k v))) = Some v.
Proof.
  intros K cmp V lt C l k v.
  leibniz (conversion.list.appending &cmp &l (Product.introduction &k &v)) in |- *.
  ipso (insertion.retrieval &k &v (convert.from.list &cmp &l)).
Qed.

(* conversion.list.independence *)
Theorem independence
  : forall {K : Type} (cmp : K -> K -> Comparison) {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (l : List (Product K V)) (p : Product K V) (j : K),
      ~ (j = Product.first p) ->
      find j (convert.from.list cmp (List.append l p)) = find j (convert.from.list cmp l).
Proof.
  intros K cmp V lt C l p j ne.
  leibniz (conversion.list.appending &cmp &l &p) in |- *.
  ipso
    (insertion.independence
      &j (Product.first &p) (Product.second &p) (convert.from.list &cmp &l) &ne).
Qed.

End list. (* conversion.list *)

End conversion. (* conversion *)

Module keys. (* keys *)

(* keys.order *)
Theorem order
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (m : Sorted cmp V),
      List.Sorted (Comparable.lt cmp) (keys m).
Proof.
  intros K cmp V lt C m.
  simpl keys in |- *.
  ipso
    (modus aequans
      (List.sortedness.mapping (Comparable.lt &cmp) Product.first (convert.into.list &m)),
      (conversion.order &m)).
Qed.

(* keys.length *)
Theorem length
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} (m : Sorted cmp V),
      (|| keys m ||)%list = size m.
Proof.
  intros K cmp V m.
  simpl keys in |- *.
  leibniz (List.mapping.preservation.length Product.first (convert.into.list &m)) in |- *.
  ipso (conversion.size &m).
Qed.

(* A key is in the list exactly when the map holds a value at it: the pair
 * found by [find] is a member of the tree, and a member's key is found.
 *)
(* keys.membership *)
Theorem membership
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (k : K) (m : Sorted cmp V),
      contains k m = true <-> (keys m contains_member k)%list.
Proof.
  intros K cmp V lt C k m.
  let proof o
    : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first (convert.into.avl &m)) := Map.Sorted.order &m.
  let proof cs := membership.specification &k &m.
  let proof ks := List.mapping.membership.specification Product.first &k (convert.into.list &m).
  simpl keys in |- *.
  divide et impera.
  - intro c.
    modus aequans &cs, &c |- x.
    match &x with | introduction v e end.
    let proof ct
      := modus aequans (tree.search.specification &C &k &v (convert.into.avl &m) &o), &e.
    let proof cl
      := modus aequans
          (Tree.Binary.conversion.membership
            (Product.introduction &k &v) (Tree.Avl.convert.into.tree (convert.into.avl &m))),
          &ct.
    ipso
      (modus aequans &ks,
        (Exists.introduction
          (Product.introduction &k &v) (conjoin &cl, (Identity.reflexivity &k)))).
  - intro c.
    modus aequans &ks, &c |- x.
    match &x with | introduction p w end.
    match &w with | cp e end.
    match &p with | introduction pk pv end.
    simpl in &e.
    leibniz <- &e in &cp.
    let proof ct
      := modus aequans
          (Tree.Binary.conversion.membership
            (Product.introduction &k &pv) (Tree.Avl.convert.into.tree (convert.into.avl &m))),
          &cp.
    let proof f
      := modus aequans (tree.search.specification &C &k &pv (convert.into.avl &m) &o), &ct.
    ipso (modus aequans &cs, (Exists.introduction &pv &f)).
Qed.

End keys. (* keys *)

Module values. (* values *)

(* values.length *)
Theorem length
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} (m : Sorted cmp V),
      (|| values m ||)%list = size m.
Proof.
  intros K cmp V m.
  simpl values in |- *.
  leibniz (List.mapping.preservation.length Product.second (convert.into.list &m)) in |- *.
  ipso (conversion.size &m).
Qed.

End values. (* values *)

Module mapping. (* mapping *)

(* mapping.search *)
Theorem search
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {W : Type}
      (f : V -> W) (k : K) (m : Sorted cmp V),
      find k (map f m) = Option.map f (find k m).
Proof.
  intros K cmp V W f k m.
  match &m with | introduction t p end.
  simpl find, map, convert.into.avl in |- *.
  rm &p.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - simpl in |- *.
    quod idem est.
  - match &b with | introduction bk bv end.
    simpl in |- *.
    match (&cmp &k &bk) with | | | end.
    + ipso &IHl.
    + simpl Option.map in |- *.
      quod idem est.
    + ipso &IHr.
Qed.

(* mapping.keys *)
Theorem keys
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {W : Type}
      (f : V -> W) (m : Sorted cmp V),
      keys (map f m) = keys m.
Proof.
  intros K cmp V W f m.
  match &m with | introduction t p end.
  simpl keys, map, convert.into.list, convert.into.avl in |- *.
  leibniz
    <- (Tree.Binary.conversion.mapping
        Product.first (Tree.Avl.convert.into.tree (Tree.Avl.map (Product.map_second &f) &t))),
    <- (Tree.Binary.conversion.mapping Product.first (Tree.Avl.convert.into.tree &t)),
    <- (Tree.Avl.mapping.commutation.conversion.tree
        Product.first (Tree.Avl.map (Product.map_second &f) &t)),
    <- (Tree.Avl.mapping.commutation.conversion.tree Product.first &t),
    (tree.mapping.projection &f &t)
    in |- *.
  quod idem est.
Qed.

(* Both sides are carried to the tree, where taking the values after [f]
 * and applying [f] after taking the values are one map, by composition and
 * extensionality.
 *)
(* mapping.values *)
Theorem values
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {W : Type}
      (f : V -> W) (m : Sorted cmp V),
      values (map f m) = List.map f (values m).
Proof.
  intros K cmp V W f m.
  match &m with | introduction t p end.
  simpl values, map, convert.into.list, convert.into.avl in |- *.
  lemma same
    : forall (q : Product &K &V), Product.second (Product.map_second &f q) = &f (Product.second q).
  {
    intro q.
    match &q with | introduction a b end.
    simpl in |- *.
    quod idem est.
  }
  leibniz
    <- (Tree.Binary.conversion.mapping
        Product.second (Tree.Avl.convert.into.tree (Tree.Avl.map (Product.map_second &f) &t))),
    <- (Tree.Binary.conversion.mapping Product.second (Tree.Avl.convert.into.tree &t)),
    <- (Tree.Binary.conversion.mapping
        &f (Tree.Binary.map Product.second (Tree.Avl.convert.into.tree &t))),
    <- (Tree.Avl.mapping.commutation.conversion.tree
        Product.second (Tree.Avl.map (Product.map_second &f) &t)),
    <- (Tree.Avl.mapping.commutation.conversion.tree Product.second &t),
    <- (Tree.Avl.mapping.commutation.conversion.tree &f (Tree.Avl.map Product.second &t)),
    (Tree.Avl.mapping.composition (Product.map_second &f) Product.second &t),
    (Tree.Avl.mapping.composition Product.second &f &t),
    (Tree.Avl.mapping.extensionality
      (fun (q : Product &K &V) . Product.second (Product.map_second &f q))
      (fun (q : Product &K &V) . &f (Product.second q)) &t &same)
    in |- *.
  quod idem est.
Qed.

(* mapping.size *)
Theorem size
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {W : Type}
      (f : V -> W) (m : Sorted cmp V),
      size (map f m) = size m.
Proof.
  intros K cmp V W f m.
  match &m with | introduction t p end.
  simpl size, map, convert.into.avl in |- *.
  ipso (Tree.Avl.mapping.preservation.size (Product.map_second &f) &t).
Qed.

End mapping. (* mapping *)

Module filtering. (* filtering *)

(* The fold runs over a map [acc] and a list [l] of pairs: a value is found
 * at [k] in the end exactly when it was found in [acc] and every pair of [l]
 * at [k] passes [p]. A pair of the list of [m] is what [find] finds in [m],
 * so the one pair at [k] is the one with the value found.
 *)
(* filtering.retrieval *)
Theorem retrieval
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (p : K -> V -> Bool) (k : K) (v : V) (m : Sorted cmp V),
      find k (filter p m) = Some v <-> find k m = Some v /\ p k v = true.
Proof.
  intros K cmp V lt C p k v m.
  lemma general
    : forall (l : List (Product &K &V)) (acc : Sorted &cmp &V),
        find &k
          (List.fold_left
            (fun (a : Sorted &cmp &V) (q : Product &K &V) .
              match &p (Product.first q) (Product.second q) with
              | true  => a
              | false => remove (Product.first q) a
              end)
            acc l)
          = Some &v
        <-> find &k acc = Some &v
            /\ (forall (w : &V),
                  (l contains_member (Product.introduction &k w))%list -> &p &k w = true).
  {
    intro l.
    match &l with | | q l' by IH end per List.induction.
    - intro acc.
      simpl in |- *.
      divide et impera.
      + intro f.
        lemma none : forall (w : &V), Falsum -> &p &k w = true.
        {
          intros w x.
          ex &x quodlibet.
        }
        ipso (conjoin &f, &none).
      + intro h.
        match &h with | f _ end.
        ipso &f.
    - intro acc.
      match &q with | introduction j u end.
      simpl in |- *.
      match (&p &j &u) with | | end |- c.
      + let proof i := &IH &acc.
        divide et impera.
        * intro h.
          modus aequans &i, &h |- both.
          match &both with | fa rest end.
          lemma every
            : forall (w : &V),
                (Product.introduction &k w = Product.introduction &j &u
                  \/ (&l' contains_member (Product.introduction &k w))%list)
                -> &p &k w = true.
          {
            intros w d.
            match &d with | e | mk end.
            - match (Product.introduction.injectivity &e) with | kj wu end.
              leibniz &kj, &wu in |- *.
              ipso &c.
            - ipso (&rest &w &mk).
          }
          ipso (conjoin &fa, &every).
        * intro h.
          match &h with | fa every end.
          lemma rest
            : forall (w : &V),
                (&l' contains_member (Product.introduction &k w))%list -> &p &k w = true.
          {
            intros w mk.
            ipso (&every &w (disjoin _, &mk)).
          }
          ipso (modus aequans &i, (conjoin &fa, &rest)).
      + let proof i := &IH (remove &j &acc).
        match (Comparable.eq &cmp &k &j) with | | end |- d.
        * modus aequans (Comparable.comparison.equality.reflection &k &j), &d |- kj.
          leibniz &kj in |- *.
          leibniz &kj in &i.
          divide et impera.
          -- intro h.
            modus aequans &i, &h |- both.
            match &both with | fr _ end.
            leibniz (removal.absence &j &acc) in &fr.
            ex &fr quodlibet.
          -- intro h.
            match &h with | _ every end.
            let proof pu := &every &u (disjoin (refl (Product.introduction &j &u)), _).
            leibniz &c in &pu.
            ex &pu quodlibet.
        * modus aequans (Comparable.comparison.equality.refutation &k &j), &d |- nkj.
          let proof same := removal.independence &k &j &acc &nkj.
          leibniz &same in &i.
          divide et impera.
          -- intro h.
            modus aequans &i, &h |- both.
            match &both with | fa rest end.
            lemma every
              : forall (w : &V),
                  (Product.introduction &k w = Product.introduction &j &u
                    \/ (&l' contains_member (Product.introduction &k w))%list)
                  -> &p &k w = true.
            {
              intros w e.
              match &e with | ek | mk end.
              - match (Product.introduction.injectivity &ek) with | kj _ end.
                ex (&nkj &kj) quodlibet.
              - ipso (&rest &w &mk).
            }
            ipso (conjoin &fa, &every).
          -- intro h.
            match &h with | fa every end.
            lemma rest
              : forall (w : &V),
                  (&l' contains_member (Product.introduction &k w))%list -> &p &k w = true.
            {
              intros w mk.
              ipso (&every &w (disjoin _, &mk)).
            }
            ipso (modus aequans &i, (conjoin &fa, &rest)).
  }
  let proof g := &general (convert.into.list &m) &m.
  divide et impera.
  - intro h.
    modus aequans &g, &h |- both.
    match &both with | fa every end.
    ipso (conjoin &fa, (&every &v (modus aequans (conversion.retrieval &k &v &m), &fa))).
  - intro h.
    match &h with | fa pv end.
    lemma every
      : forall (w : &V),
          (convert.into.list &m contains_member (Product.introduction &k w))%list
          -> &p &k w = true.
    {
      intros w mk.
      modus aequans (conversion.retrieval &k &w &m), &mk |- fw.
      leibniz &fa in &fw.
      let proof vw := Option.some.injectivity &fw.
      leibniz <- &vw in |- *.
      ipso &pv.
    }
    ipso (modus aequans &g, (conjoin &fa, &every)).
Qed.

End filtering. (* filtering *)

Module test. (* test *)

(* test.reflection *)
Theorem reflection
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type}
      (tester : Product K V -> Product K V -> Bool),
      Discernible tester ->
      forall (m1 : Sorted cmp V) (m2 : Sorted cmp V), test tester m1 m2 = true <-> m1 = m2.
Proof.
  intros K cmp V tester D m1 m2.
  simpl test in |- *.
  let proof r := Tree.Avl.test.reflection &tester &D (convert.into.avl &m1) (convert.into.avl &m2).
  divide et impera.
  - intro e.
    ipso (conversion.injectivity &m1 &m2 (modus aequans &r, &e)).
  - intro e.
    ipso (modus aequans &r, (congru convert.into.avl, &e)).
Qed.

End test. (* test *)

(* A map tells its values apart when its pairs do. *)
Instance discernible
  : forall {K : Type} {cmp : K -> K -> Comparison} {V : Type}
      {tester : Product K V -> Product K V -> Bool},
      Discernible tester -> Discernible (@test K cmp V tester) :=
  fun (K : Type) (cmp : K -> K -> Comparison) (V : Type)
    (tester : Product K V -> Product K V -> Bool) (D : Discernible tester) .
    ({| Discernible.reflection := test.reflection tester D |}).

End Sorted. (* Map.Sorted *)

Abbreviation Sorted := Sorted.T.

End Map. (* Map *)

Existing Instance Map.Sorted.discernible.
