(lang dune 3.21)
(using rocq 0.11)

(name rocq-jw)
(version 0.7.0)
(generate_opam_files true)
(opam_file_location inside_opam_directory)
(formatting (enabled_for dune ocaml))

(source (github jwa-software/JW))
(license PolyForm-Noncommercial-1.0.0)
(authors "Junzhe Wang")
(maintainers "Junzhe Wang <research@junzhewang.de>")

(package
 (name rocq-jw)
 (synopsis "A layered Rocq library of data structures, algebra, relations and tactics")
 (description
  "JW is a general-purpose Rocq library organised in layers, each a separate theory under the logical root JW: Dialect, Core, Tactics, Algebra, Relation, Types, Coding and Axioms. Clients import a layer with From JW Require Import <Layer>.All, or everything but the axiom layer with From JW Require Import All.")
 (depends
  (rocq-core (and (>= 9.3) (< 9.4~)))
  (ocamlformat (and :with-dev-setup (= 0.30.0))))
 (tags (rocq "logpath:JW")))
